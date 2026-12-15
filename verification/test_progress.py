"""Synthetic, temporary receipts exercise rejection rules, never certify proofs."""
from copy import deepcopy
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import xml.etree.ElementTree as ET

from check_campaign import verify
from progress import (ROOT, DEFAULT_OUTPUT, CATALOG, SNAPSHOT, build_model,
                      capture, html_view, load, manifest_groups, proof_digest,
                      proof_input, svg, write_json)


class ModelTests(unittest.TestCase):
    def setUp(self):
        self.catalog = load(ROOT / CATALOG)
        self.snapshot = load(DEFAULT_OUTPUT / SNAPSHOT)
        self.current = manifest_groups(ROOT)

    def model(self):
        return build_model(self.catalog, self.current, self.snapshot, False)

    def test_inventory_and_visuals(self):
        m = self.model()
        items = [item for section in m['sections'] for item in section['items']]
        # Every current or historically audited group appears once, including
        # unmapped groups. No L4 promotion is inferred from L2/L3.
        self.assertEqual(len(items), m['total'])
        self.assertEqual({i['audit_group'] for i in items if 'audit_group' in i and i['audit_group'] in (self.current.keys() | self.snapshot['groups'].keys())}, self.current.keys() | self.snapshot['groups'].keys())
        self.assertEqual(len({i['id'] for i in items}), len(items))
        self.assertEqual(m['counts'].get('L4', 0), 0)
        parsed = ET.fromstring(svg(m))
        self.assertEqual(len(parsed.findall('.//{http://www.w3.org/2000/svg}circle')), len(items)+7)
        self.assertEqual(html_view(m).count('<details data-state='), len(items))

    def test_changed_scope_pending(self):
        group = next(iter(self.current))
        self.current[group]['signature'] = 'changed'
        self.assertEqual(next(i for s in self.model()['sections'] for i in s['items'] if i.get('audit_group') == group)['state'], 'pending')

    def test_new_group_visible(self):
        self.current['SyntheticNewGroup'] = deepcopy(next(iter(self.current.values())))
        m = self.model()
        self.assertTrue(any(i.get('audit_group') == 'SyntheticNewGroup' and i['state'] == 'pending' for s in m['sections'] for i in s['items']))

    def test_duplicate_mapping_rejected(self):
        item = deepcopy(next(i for s in self.catalog['sections'] for i in s['items'] if 'audit_group' in i))
        item['id'] += '.duplicate'
        self.catalog['sections'][0]['items'].append(item)
        with self.assertRaisesRegex(ValueError, 'duplicate mapped audit group'):
            self.model()

    def test_removed_group_not_promoted(self):
        group = next(iter(self.snapshot['groups']))
        self.current.pop(group, None)
        self.assertEqual(next(i for s in self.model()['sections'] for i in s['items'] if i.get('audit_group') == group)['state'], 'pending')


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)/'repo'
        self.root.mkdir()
        self.evidence = Path(self.tmp.name)/'evidence'
        self.evidence.mkdir()
        names = subprocess.check_output(['git','-C',str(ROOT),'ls-files','--cached','--others','--exclude-standard','-z']).decode().split('\0')
        for name in sorted(set(names)):
            if proof_input(name):
                dest = self.root/name
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT/name, dest)
        self.git('init', '-q')
        self.git('add', '.')
        self.git('-c','user.name=Synthetic test','-c','user.email=test@example.invalid','commit','-qm','Synthetic test inputs')
        self.commit = self.git('rev-parse','HEAD').strip()
        for name, value in [('commit.txt',self.commit),('run-id.txt','1'),('run-attempt.txt','1'),('job-status.txt','success'),('gate-self-test.log','Ran 8 tests in 0.001s\n\nOK')]:
            (self.evidence/name).write_text(value+'\n')
        for rel in ('lean-toolchain','lakefile.toml','lake-manifest.json','verification/theorems.json','verification/campaign-l2.json','verification/campaign-l3.json','benchmarks/cases.json'):
            shutil.copyfile(self.root/rel,self.evidence/Path(rel).name)
        names = load(self.root/'verification/theorems.json')
        cases = load(self.root/'benchmarks/cases.json')['cases']
        # These are deliberately invented receipts in a disposable test repo.
        # Never copy them into the committed historical snapshot or real evidence.
        write_json(self.evidence/'axiom-receipt.json',{'status':'pass','expected':len(names),'audited':len(names),'dependencies':{n:[] for n in names},'failures':[]})
        write_json(self.evidence/'benchmark-receipt.json',{'status':'pass','results':[{'id':c['id'],'status':'pass'} for c in cases]})
        verify(self.evidence,self.root)

    def git(self,*args):
        return subprocess.check_output(['git','-C',str(self.root),*args],text=True)

    def test_accept_matching_receipts_and_docs_only_change(self):
        (self.root/'README.md').write_text('Synthetic documentation-only change')
        self.git('add','README.md')
        self.git('-c','user.name=Synthetic test','-c','user.email=test@example.invalid','commit','-qm','Docs-only test')
        snap = capture(self.root,self.evidence)
        self.assertEqual(snap['commit'],self.commit)
        self.assertEqual(snap['proof_digest'],proof_digest(self.root))
        self.assertEqual(sum(g['theorems'] for g in snap['groups'].values()),snap['theorems'])
        self.assertTrue(all(g['level'] in (2,3) for g in snap['groups'].values()))

    def test_ci_capture_before_final_status(self):
        (self.evidence/'job-status.txt').unlink()
        env = {'GITHUB_ACTIONS':'true','GITHUB_SHA':self.commit,
               'GITHUB_RUN_ID':'1','GITHUB_RUN_ATTEMPT':'1'}
        with patch.dict('os.environ', env):
            self.assertEqual(capture(self.root,self.evidence,ci=True)['commit'],self.commit)

    def test_ci_rejects_mismatched_environment(self):
        env = {'GITHUB_ACTIONS':'true','GITHUB_SHA':self.commit,
               'GITHUB_RUN_ID':'2','GITHUB_RUN_ATTEMPT':'1'}
        with patch.dict('os.environ', env):
            with self.assertRaisesRegex(ValueError,'differs from Actions environment'):
                capture(self.root,self.evidence,ci=True)

    def test_failed_job_rejected(self):
        (self.evidence/'job-status.txt').write_text('failure\n')
        with self.assertRaisesRegex(ValueError,'job did not succeed'):
            capture(self.root,self.evidence)

    def test_changed_proof_inputs_rejected(self):
        with (self.root/'lean/AxiomGeo.lean').open('a') as f:
            f.write('\n-- Changed test input\n')
        with self.assertRaisesRegex(ValueError,'proof inputs differ'):
            capture(self.root,self.evidence)

    def test_bad_receipt_rejected(self):
        p = self.evidence/'axiom-receipt.json'
        bad = load(p)
        bad['dependencies'][next(iter(bad['dependencies']))] = ['sorryAx']
        write_json(p,bad)
        with self.assertRaisesRegex(ValueError,'receipt failed'):
            capture(self.root,self.evidence)

    def test_tampered_campaign_receipt_rejected(self):
        p = self.evidence/'campaign-l3-receipt.json'
        bad = load(p)
        bad['groups'][next(iter(bad['groups']))]['audited'] += 1
        write_json(p,bad)
        with self.assertRaisesRegex(ValueError,'receipt failed or disagrees'):
            capture(self.root,self.evidence)

    def test_mismatched_copied_manifest_rejected(self):
        p = self.evidence/'theorems.json'
        p.write_text(p.read_text()+'\n')
        with self.assertRaisesRegex(ValueError,'audit input differs'):
            capture(self.root,self.evidence)

    def test_missing_gate_success_rejected(self):
        (self.evidence/'gate-self-test.log').write_text('Ran 8 tests in 0.001s\nFAILED')
        with self.assertRaisesRegex(ValueError,'missing successful gate'):
            capture(self.root,self.evidence)


if __name__ == '__main__':
    unittest.main()
