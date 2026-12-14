"""Fail closed on missing theorem audit records and unexpected axiom dependencies."""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = set(json.loads((ROOT / "verification/theorems.json").read_text()))
RECORD = re.compile(
    r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    re.MULTILINE,
)


def main(log_path: str, receipt_path: str) -> int:
    text = Path(log_path).read_text(errors="replace")
    records = {}
    failures = []
    for name, raw in RECORD.findall(text):
        if name in records:
            failures.append(f"duplicate record: {name}")
        records[name] = sorted(a.strip() for a in raw.split(",") if a.strip())
    failures += [f"missing record: {name}" for name in sorted(EXPECTED - records.keys())]
    failures += [f"unexpected record: {name}" for name in sorted(records.keys() - EXPECTED)]
    for name, axioms in records.items():
        bad = set(axioms) - ALLOWED
        if bad:
            failures.append(f"{name}: unexpected axioms {sorted(bad)}")
    for path in (ROOT / "lean").rglob("*.lean"):
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit)\b|(?m:^\s*(?:private\s+)?axiom\s)", source):
            failures.append(f"placeholder or new axiom token in {path.relative_to(ROOT)}")
    receipt = {"status": "pass" if not failures else "fail", "expected": len(EXPECTED),
               "audited": len(records), "allowed_axioms": sorted(ALLOWED),
               "dependencies": records, "failures": failures}
    Path(receipt_path).write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k != "dependencies"}, indent=2))
    return int(bool(failures))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check_audit.py LEAN_LOG RECEIPT_JSON")
    raise SystemExit(main(*sys.argv[1:]))
