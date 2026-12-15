"""Gate self-tests use synthetic receipts, never scientific proof evidence."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from check_campaign import ROOT, verify


class CampaignGateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / "verification").mkdir()
        (self.root / "benchmarks").mkdir()
        for p in (ROOT / "verification").glob("*.json"):
            shutil.copyfile(p, self.root / "verification" / p.name)
        shutil.copyfile(ROOT / "benchmarks/cases.json", self.root / "benchmarks/cases.json")
        self.output = self.root / "synthetic-only"
        self.output.mkdir()
        self.names = json.loads((self.root / "verification/theorems.json").read_text())
        cases = json.loads((self.root / "benchmarks/cases.json").read_text())["cases"]
        self.audit = {"status": "pass", "audited": len(self.names), "expected": len(self.names),
                      "failures": [], "dependencies": {n: [] for n in self.names}}
        self.bench = {"status": "pass", "results": [{"id": c["id"], "status": "pass"} for c in cases]}

    def run_gate(self):
        for name, data in [("axiom-receipt.json", self.audit), ("benchmark-receipt.json", self.bench)]:
            (self.output / name).write_text(json.dumps(data))
        return [r["status"] for r in verify(self.output, self.root)]

    def test_complete(self):
        self.assertEqual(self.run_gate(), ["pass", "pass"])

    def test_missing_theorem(self):
        del self.audit["dependencies"][self.names[0]]
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_forbidden_axiom(self):
        self.audit["dependencies"][self.names[0]] = ["unexpected_axiom"]
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_missing_case(self):
        self.bench["results"].pop()
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_bad_prerequisite(self):
        p = self.root / "verification/campaign-l3.json"
        data = json.loads(p.read_text())
        data["requires_l2_campaign"] = "wrong"
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["pass", "fail"])

    def test_duplicate_group(self):
        p = self.root / "verification/campaign-l3.json"
        data = json.loads(p.read_text())
        data["groups"]["Duplicated"] = copy.deepcopy(next(iter(data["groups"].values())))
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_missing_physics_group(self):
        p = self.root / "verification/campaign-l2.json"
        data = json.loads(p.read_text())
        del data["groups"]["Potential"]
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_missing_numerical_group(self):
        p = self.root / "verification/campaign-l3.json"
        data = json.loads(p.read_text())
        del data["groups"]["QuadratureReference"]
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_failed_new_reference_fixture(self):
        next(row for row in self.bench["results"] if row["id"] == "LIN2-004")["status"] = "fail"
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_invalid_new_reference_prerequisite(self):
        p = self.root / "verification/campaign-l3.json"
        data = json.loads(p.read_text())
        data["groups"]["ConvolutionReference"]["requires_l2_groups"] = ["NoSuchGroup"]
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["pass", "fail"])

    def test_failed_physics_fixture(self):
        next(row for row in self.bench["results"] if row["id"] == "DEC-003")["status"] = "fail"
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_missing_new_l2_scope(self):
        p = self.root / "verification/campaign-l2.json"
        data = json.loads(p.read_text())
        del data["groups"]["ConservativeGraph"]
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_failed_l2_boundary_fixture(self):
        next(row for row in self.bench["results"] if row["id"] == "L2-HEAT-002")["status"] = "fail"
        self.assertEqual(self.run_gate(), ["fail", "fail"])


    def test_missing_composite_quadrature_scope(self):
        p = self.root / "verification/campaign-l2.json"
        data = json.loads(p.read_text())
        del data["groups"]["CompositeMidpoint"]
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_failed_nonidentifiable_ray_fixture(self):
        next(row for row in self.bench["results"] if row["id"] == "L2-RAY-001")["status"] = "fail"
        self.assertEqual(self.run_gate(), ["fail", "fail"])


    def test_missing_offline_dirichlet_group(self):
        p = self.root / "verification/campaign-l2.json"
        data = json.loads(p.read_text())
        del data["groups"]["GraphDirichlet"]
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_failed_offline_joint_ambiguity_fixture(self):
        next(row for row in self.bench["results"] if row["id"] == "OFF18-JOINT-001")["status"] = "fail"
        self.assertEqual(self.run_gate(), ["fail", "fail"])


    def test_missing_offline_rayleigh_scope(self):
        p = self.root / "verification/campaign-l2.json"
        data = json.loads(p.read_text())
        del data["groups"]["RayleighSecular"]
        p.write_text(json.dumps(data))
        self.assertEqual(self.run_gate(), ["fail", "fail"])

    def test_failed_offline_finite_volume_boundary_fixture(self):
        next(row for row in self.bench["results"] if row["id"] == "OFF20-FV-002")["status"] = "fail"
        self.assertEqual(self.run_gate(), ["fail", "fail"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
