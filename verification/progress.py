"""Render the living roadmap; advance verified levels only from audited receipts.

Standard library only. No network, no automatic Git writes, no promotion of a
whole geophysical method merely because one restricted proof group passes.
"""
from __future__ import annotations

import argparse
from collections import Counter
from copy import deepcopy
import hashlib
from html import escape
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_campaign import verify

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUTPUT = ROOT / "docs/progress"
CATALOG = "verification/progress_catalog.json"
SNAPSHOT = "progress-snapshot.json"
# Gray planned work is not even an audited L0 specification. L0, L1 and L4
# have reserved visual encodings; current proof gates certify only L2/L3.
STATES = {
    "planned": ("Planned", "·", "#e2e8f0", "#475569"),
    "pending": ("Awaiting audit", "?", "#f1f5f9", "#475569"),
    "L0": ("L0 Specification", "0", "#64748b", "#ffffff"),
    "L1": ("L1 Checked properties", "1", "#805ad5", "#ffffff"),
    "L2": ("L2 Scoped correctness", "2", "#2563eb", "#ffffff"),
    "L3": ("L3 Verified reference", "3", "#d97706", "#ffffff"),
    "L4": ("L4 Native + error guarantees", "4", "#15803d", "#ffffff"),
}


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path: Path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(root), *args])


def proof_input(name: str) -> bool:
    """Exclude generated views/catalogue; include the existing proof gates."""
    return (name.startswith("lean/") or name.startswith("benchmarks/")
            or name in {"lakefile.toml", "lean-toolchain", "lake-manifest.json",
                        "verification/Audit.lean", "verification/theorems.json",
                        "verification/campaign-l2.json", "verification/campaign-l3.json",
                        "verification/check_audit.py", "verification/check_campaign.py",
                        "verification/test_campaign.py"}) and not (
                            "__pycache__/" in name or name.endswith(".pyc"))


def proof_digest(root: Path, revision: str | None = None) -> str:
    if revision:
        names = git(root, "ls-tree", "-r", "--name-only", "-z", revision)
    else:
        names = git(root, "ls-files", "--cached", "--others", "--exclude-standard", "-z")
    h = hashlib.sha256()
    for name in sorted(set(names.decode().split("\0"))):
        if not proof_input(name):
            continue
        content = git(root, "show", f"{revision}:{name}") if revision else (root / name).read_bytes()
        h.update(name.encode() + b"\0" + hashlib.sha256(content).digest())
    return h.hexdigest()


def signature(group: dict) -> str:
    return hashlib.sha256(json.dumps(group, sort_keys=True, separators=(",", ":"),
                                     ensure_ascii=False).encode()).hexdigest()


def manifest_groups(root: Path) -> dict:
    groups = {}
    for level in (2, 3):
        manifest = load(root / f"verification/campaign-l{level}.json")
        for name, group in manifest["groups"].items():
            if name in groups:
                raise ValueError(f"duplicate audit group {name}")
            groups[name] = {"level": level, "campaign": manifest["campaign"],
                            "signature": signature(group), "theorems": len(group["theorems"]),
                            "scope": group["scope"], "outside_scope": group["outside_scope"]}
    return groups


def snapshot_from_groups(root: Path, commit: str, tree: str, run_id: str,
                         attempt: str, source: str, benchmark_count: int,
                         gate_tests: int, digest: str) -> dict:
    """Internal builder. A caller must first verify authentic audit evidence."""
    groups = manifest_groups(root)
    expected = load(root / "verification/theorems.json")
    if sum(g["theorems"] for g in groups.values()) != len(expected):
        raise ValueError("audit groups do not match theorem inventory count")
    return {"schema": 1, "commit": commit, "tree": tree, "run_id": run_id,
            "run_attempt": attempt, "source": source, "proof_digest": digest,
            "theorems": len(expected), "benchmarks": benchmark_count,
            "gate_tests": gate_tests, "groups": groups}


def capture(root: Path, evidence: Path, ci: bool = False) -> dict:
    """Accept only the existing full proof gate and matching audited inputs.

    Receipt integrity checks are not a cryptographic signature. Use an actual
    successful AxiomGeo Actions artifact, not receipts from untrusted sources.
    """
    def read(name):
        return (evidence / name).read_text(encoding="utf-8").strip()

    if ci:
        if os.environ.get("GITHUB_ACTIONS") != "true":
            raise ValueError("--ci is only for the successful audit workflow step")
    elif read("job-status.txt") != "success":
        raise ValueError("audit job did not succeed")
    if (evidence / "job-status.txt").exists() and read("job-status.txt") != "success":
        raise ValueError("audit job did not succeed")
    commit = read("commit.txt")
    run_id = read("run-id.txt")
    attempt = read("run-attempt.txt")
    if not re.fullmatch(r"[0-9a-f]{40}", commit) or not re.fullmatch(r"[1-9][0-9]*", run_id) or not re.fullmatch(r"[1-9][0-9]*", attempt):
        raise ValueError("invalid audit provenance")
    if ci and (commit, run_id, attempt) != tuple(os.environ.get(k) for k in ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")):
        raise ValueError("audit provenance differs from Actions environment")
    # A docs-only follow-up commit is fine; changed proof inputs are not.
    digest = proof_digest(root, commit)
    if digest != proof_digest(root):
        raise ValueError("audited proof inputs differ from the working tree; audit them first")
    for rel in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                "verification/theorems.json", "verification/campaign-l2.json",
                "verification/campaign-l3.json", "benchmarks/cases.json"):
        if (evidence / Path(rel).name).read_bytes() != (root / rel).read_bytes():
            raise ValueError(f"audit input differs: {rel}")
    # Re-run the existing evidence gate against copies, without rewriting the
    # original receipts or relaxing any of their requirements.
    with tempfile.TemporaryDirectory() as tmp:
        tmpdir = Path(tmp)
        for name in ("axiom-receipt.json", "benchmark-receipt.json"):
            shutil.copyfile(evidence / name, tmpdir / name)
        receipts = verify(tmpdir, root)
        for level, receipt in zip((2, 3), receipts):
            if receipt["status"] != "pass" or receipt != load(evidence / f"campaign-l{level}-receipt.json"):
                raise ValueError(f"L{level} receipt failed or disagrees with proof gate")
    log = read("gate-self-test.log")
    tests = re.search(r"(?m)^Ran (\d+) tests? in ", log)
    if not tests or not re.search(r"(?m)^OK\s*$", log):
        raise ValueError("missing successful gate self-test result")
    return snapshot_from_groups(root, commit, git(root, "rev-parse", f"{commit}^{{tree}}").decode().strip(),
                                run_id, attempt, "github-actions-receipts",
                                len(load(evidence / "benchmark-receipt.json")["results"]),
                                int(tests.group(1)), digest)


def build_model(catalog: dict, current: dict, snapshot: dict, changed: bool) -> dict:
    sections = deepcopy(catalog["sections"])
    seen_ids, seen_groups = set(), set()
    for section in sections:
        for item in section["items"]:
            if item["id"] in seen_ids:
                raise ValueError(f"duplicate roadmap ID: {item['id']}")
            seen_ids.add(item["id"])
            group = item.get("audit_group")
            if group:
                if group in seen_groups:
                    raise ValueError(f"duplicate mapped audit group: {group}")
                seen_groups.add(group)
    # Do not silently drop newly declared groups while the catalogue is being
    # maintained. Move these into the appropriate section in the next patch.
    unmapped = (current.keys() | snapshot["groups"].keys()) - seen_groups
    if unmapped:
        sections.append({"id": "unmapped", "title": "New / unmapped audit groups", "items": [
            {"id": f"audit.{name}", "title": name, "audit_group": name} for name in sorted(unmapped)]})
    counts = Counter()
    for section in sections:
        for item in section["items"]:
            group = item.get("audit_group")
            declared = current.get(group)
            audited = snapshot["groups"].get(group)
            if declared and audited and declared["signature"] == audited["signature"] and declared["level"] == audited["level"]:
                item.update(state=f"L{audited['level']}", evidence=audited)
            elif declared or audited:
                item.update(state="pending", evidence=declared or audited)
                if audited:
                    item["previous"] = f"L{audited['level']} in last successful audit"
            else:
                item["state"] = "planned"
            counts[item["state"]] += 1
    return {"sections": sections, "counts": dict(counts), "total": sum(counts.values()),
            "snapshot": snapshot, "changed": changed}


def status_text(item):
    state = item["state"]
    evidence = item.get("evidence")
    return state + (f" · {evidence['theorems']} statements" if evidence else "")


def audit_url(model):
    return f"https://github.com/ahartikainen/AxiomGeo/actions/runs/{model['snapshot']['run_id']}"


def description(model):
    snap, counts = model["snapshot"], model["counts"]
    return (f"{model['total']} scoped work items · {sum(counts.get('L'+str(n),0) for n in range(5))} audited groups · "
            f"{snap['theorems']} statements in last successful audit")


def source_line(model):
    snap = model["snapshot"]
    return f"Audit {snap['run_id']} · {snap['commit'][:7]} · {snap['benchmarks']} fixtures · {snap['gate_tests']} gate tests"


def note(model):
    return ("Proof inputs differ from the last successful audit; levels are historical scope evidence."
            if model["changed"] else "Levels refer to restricted audited scopes, not whole methods or current-HEAD certification.")


def svg(model):
    # Single-column overview at mobile-friendly aspect ratio. Labels for each
    # circle are available in the standalone HTML and GitHub-readable table.
    W, margin, step, per_row = 840, 30, 36, 21
    y = 206
    layouts = []
    for section in model["sections"]:
        rows = (len(section["items"]) + per_row - 1) // per_row
        height = 50 + 36 * rows
        layouts.append((section, y, height))
        y += height + 10
    H = y + 61
    esc = lambda s: escape(str(s), quote=True)
    parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" role="img" aria-labelledby="map-title map-desc">',
             '<title id="map-title">AxiomGeo library verification map</title>',
             f'<desc id="map-desc">{esc(description(model))}. Each circle is a scoped roadmap item. {esc(note(model))}</desc>',
             '<style>text{font-family:system-ui,-apple-system,Segoe UI,sans-serif}.heading{font-weight:700;fill:#0f172a}.meta{fill:#475569}.circle-text{font-weight:700;text-anchor:middle;dominant-baseline:central}</style>',
             f'<rect width="{W}" height="{H}" rx="14" fill="#f8fafc"/>',
             '<text x="30" y="42" class="heading" font-size="29">AxiomGeo · verification map</text>',
             f'<text x="30" y="72" class="meta" font-size="18">{esc(description(model))}</text>',
             f'<text x="30" y="98" class="meta" font-size="15">{esc(source_line(model))}</text>']
    legend = [("planned", "Planned"), ("pending", "Pending"), ("L0", "L0 Spec"), ("L1", "L1 Properties"),
              ("L2", "L2 Correct"), ("L3", "L3 Reference"), ("L4", "L4 Native")]
    for i, (state, label) in enumerate(legend):
        x = 30 + (i % 4) * 195
        yy = 126 + (i // 4) * 32
        parts.append(dot_svg(state, x+12, yy, 12, f"{label}: {model['counts'].get(state,0)}", 13))
        parts.append(f'<text x="{x+30}" y="{yy+5}" class="meta" font-size="15">{esc(label)} ({model["counts"].get(state,0)})</text>')
    for section, yy, height in layouts:
        n = len(section["items"])
        complete = sum(item["state"].startswith("L") for item in section["items"])
        parts += [f'<rect x="20" y="{yy}" width="800" height="{height}" rx="9" fill="white" stroke="#e2e8f0"/>',
                  f'<text x="30" y="{yy+27}" class="heading" font-size="19">{esc(section["title"])}</text>',
                  f'<text x="805" y="{yy+27}" text-anchor="end" class="meta" font-size="15">{complete}/{n} audited</text>']
        for i, item in enumerate(section["items"]):
            x = margin+15+(i % per_row)*step
            cy = yy+50+(i // per_row)*step
            tip = f"{item['id']}: {item['title']} — {status_text(item)}"
            parts.append(dot_svg(item["state"], x, cy, 14, tip, 15))
    parts += [f'<text x="30" y="{H-35}" class="meta" font-size="14">{esc(note(model))}</text>',
              f'<text x="30" y="{H-14}" class="meta" font-size="14">One circle per item. See the full inventory for exact scope and outstanding obligations.</text>', '</svg>']
    return "\n".join(parts)+"\n"


def dot_svg(state, x, y, radius, tip, font):
    _, glyph, bg, fg = STATES[state]
    stroke = '#94a3b8' if state in ('planned','pending') else bg
    dash = ' stroke-dasharray="3 2"' if state == 'pending' else ''
    return (f'<g><title>{escape(tip)}</title><circle cx="{x}" cy="{y}" r="{radius}" fill="{bg}" stroke="{stroke}"{dash}/>'
            f'<text x="{x}" y="{y}" font-size="{font}" fill="{fg}" class="circle-text">{glyph}</text></g>')


def markdown(model):
    lines = ["# AxiomGeo full progress inventory", "", description(model), "",
             f"Last successful [audit {model['snapshot']['run_id']}]({audit_url(model)}): `{model['snapshot']['commit']}`. "
             f"{model['snapshot']['benchmarks']} fixtures, {model['snapshot']['gate_tests']} gate tests.", "",
             note(model), "", "Each row is a scoped task, not a weighted fraction of the entire project. "
             "Planned means not yet audited; no L4 status is inferred from L2/L3 receipts.", "",
             "| State | Items | Meaning |", "|---|---:|---|"]
    for state, (label, _, _, _) in STATES.items():
        lines.append(f"| {state} | {model['counts'].get(state,0)} | {label} |")
    for section in model["sections"]:
        lines.extend(["", f"## {section['title']}", "", "| Item | Status | Scope / remaining obligations |", "|---|---|---|"])
        for item in section["items"]:
            evidence = item.get("evidence")
            details = "Planned work item; no audited scope yet."
            if evidence:
                details = f"{evidence['scope']}. **Outside this scope:** {evidence['outside_scope']}."
                if item.get("previous"):
                    details += " Previously: " + item["previous"] + "."
            lines.append(f"| {item['title']} (`{item['id']}`) | {status_text(item)} | {details.replace('|','&#124;')} |")
    return "\n".join(lines)+"\n"


def html_view(model):
    esc = lambda s: escape(str(s), quote=True)
    parts = ['<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>AxiomGeo progress</title>', '''<style>
:root{color-scheme:light dark;--bg:#f8fafc;--panel:#fff;--fg:#0f172a;--muted:#475569;--line:#cbd5e1;--accent:#2563eb} @media(prefers-color-scheme:dark){:root{--bg:#0b1220;--panel:#151e30;--fg:#e2e8f0;--muted:#a9b7cb;--line:#334155;--accent:#93c5fd}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--fg);font:16px/1.5 system-ui,sans-serif}main{max-width:1180px;margin:auto;padding:24px}h1{font-size:clamp(26px,4vw,36px);line-height:1.15;margin:0 0 10px}h2{font-size:19px;margin:0 0 12px}p{margin:8px 0}.muted{color:var(--muted)}a{color:var(--accent)}.legend,.filters{display:flex;flex-wrap:wrap;gap:12px;align-items:center;margin:20px 0}.legend span{display:inline-flex;align-items:center;gap:6px;font-size:13px}.dot{display:inline-grid;place-items:center;flex:none;width:29px;height:29px;border-radius:50%;font-weight:700;font-size:14px}.filters input,.filters select{font:inherit;padding:9px 12px;border:1px solid var(--line);border-radius:8px;background:var(--panel);color:var(--fg)}.filters input{flex:1;min-width:190px}.grid{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(100%,345px),1fr));gap:16px;align-items:start}.section{border:1px solid var(--line);border-radius:12px;padding:16px;background:var(--panel)}details{border-top:1px solid var(--line);padding:10px 0}details:first-of-type{border-top:0}summary{cursor:pointer;display:flex;align-items:center;gap:9px;list-style:none}summary::after{content:'+';margin-left:auto;color:var(--muted)}details[open] summary::after{content:'−'}summary::-webkit-details-marker{display:none}.details{padding-left:38px;font-size:14px;color:var(--muted)}code{overflow-wrap:anywhere;font-size:12px}[hidden]{display:none!important}.count{font-size:13px;font-weight:400;color:var(--muted)}footer{margin-top:24px;font-size:13px;color:var(--muted)}
</style></head><body><main>''', '<h1>AxiomGeo · verification map</h1>',
             f'<p>{esc(description(model))}</p>',
             f'<p class="muted"><a href="{audit_url(model)}">{esc(source_line(model))}</a></p>',
             f'<p class="muted">{esc(note(model))} Click any item for scope and remaining work.</p>', '<div class="legend">']
    def dot(state):
        label, glyph, bg, fg = STATES[state]
        return f'<span class="dot" style="background:{bg};color:{fg}" title="{esc(label)}" aria-label="{esc(label)}">{glyph}</span>'
    for state, (label, _, _, _) in STATES.items():
        parts.append(f'<span>{dot(state)} {esc(label)} ({model["counts"].get(state,0)})</span>')
    parts.extend(['</div><div class="filters"><label for="search">Find task</label><input id="search" type="search" placeholder="e.g. Maxwell, calibration, FEM"><label for="level">Status</label><select id="level"><option value="all">All levels</option>'])
    for state, (label, _, _, _) in STATES.items():
        parts.append(f'<option value="{state}">{esc(label)}</option>')
    parts.append('</select><span id="visible" aria-live="polite"></span></div><div class="grid">')
    for section in model["sections"]:
        parts.append(f'<section class="section"><h2>{esc(section["title"])} <span class="count">({len(section["items"])})</span></h2>')
        for item in section["items"]:
            evidence = item.get("evidence")
            parts.append(f'<details data-state="{item["state"]}"><summary>{dot(item["state"])}<span>{esc(item["title"])}</span></summary><div class="details"><p><code>{esc(item["id"])}</code> · {esc(status_text(item))}</p>')
            if evidence:
                parts.append(f'<p><strong>Scope:</strong> {esc(evidence["scope"])}</p><p><strong>Outside scope:</strong> {esc(evidence["outside_scope"])}</p>')
                if item.get("previous"):
                    parts.append(f'<p>Previously: {esc(item["previous"])}</p>')
            else:
                parts.append('<p>Planned roadmap item; no audited scope yet.</p>')
            parts.append('</div></details>')
        parts.append('</section>')
    parts.extend(['</div><footer>One circle per task. Task counts are not a weighted percentage of library completion. Green is reserved for verified L4; the current audit supports L2 and L3 only. Laboratory characterization is deferred.</footer></main>', '''<script>
const search=document.querySelector('#search'), level=document.querySelector('#level'), sections=[...document.querySelectorAll('.section')];
function filter(){let n=0;const q=search.value.trim().toLowerCase();for(const section of sections){let m=0;for(const item of section.querySelectorAll('details')){const show=(level.value==='all'||item.dataset.state===level.value)&&(!q||(section.querySelector('h2').textContent+' '+item.textContent).toLowerCase().includes(q));item.hidden=!show;if(show)m++;}section.hidden=!m;n+=m;}document.querySelector('#visible').textContent=n+' tasks shown';}search.addEventListener('input',filter);level.addEventListener('change',filter);filter();
</script></body></html>'''])
    return "\n".join(parts)+"\n"


def render(root: Path, snapshot: dict, output: Path):
    model = build_model(load(root / CATALOG), manifest_groups(root), snapshot,
                        proof_digest(root) != snapshot["proof_digest"])
    output.mkdir(parents=True, exist_ok=True)
    write_json(output / SNAPSHOT, snapshot)
    (output / "progress.svg").write_text(svg(model), encoding="utf-8")
    (output / "progress.html").write_text(html_view(model), encoding="utf-8")
    (output / "progress.md").write_text(markdown(model), encoding="utf-8")
    print(json.dumps({"items": model["total"], "states": model["counts"], "audited_theorems": snapshot["theorems"], "proof_inputs_changed": model["changed"]}))
    return model


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("render", help="regenerate views from committed last successful audit")
    p.add_argument("--snapshot", type=Path, default=DEFAULT_OUTPUT / SNAPSHOT)
    p.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    p = sub.add_parser("capture", help="advance snapshot using the consolidated audit evidence")
    p.add_argument("evidence", type=Path)
    p.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    p.add_argument("--ci", action="store_true", help="only for the successful in-workflow audit step")
    args = parser.parse_args()
    try:
        snap = load(args.snapshot) if args.command == "render" else capture(ROOT, args.evidence, args.ci)
        render(ROOT, snap, args.output)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"progress: {exc}\n")


if __name__ == "__main__":
    main()
