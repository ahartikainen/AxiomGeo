"""Summarize checked analytical L2 obligations; never certify physical assumptions."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def main(output: Path) -> int:
    manifest = json.loads((ROOT / "verification/campaign-l2.json").read_text())
    expected = json.loads((ROOT / "verification/theorems.json").read_text())
    cases = json.loads((ROOT / "benchmarks/cases.json").read_text())["cases"]
    audits = json.loads((output / "axiom-receipt.json").read_text())
    benchmarks = json.loads((output / "benchmark-receipt.json").read_text())
    groups = manifest["groups"]
    declared = [name for group in groups.values() for name in group["theorems"]]
    errors = []
    if len(set(declared)) != len(declared) or sorted(declared) != sorted(expected):
        errors.append("campaign must partition the entire theorem manifest")
    deps = audits.get("dependencies", {})
    if (audits.get("status") != "pass" or audits.get("failures") or
            set(deps) != set(expected) or audits.get("audited") != len(expected) or
            audits.get("expected") != len(expected)):
        errors.append("missing or failed full axiom audit")
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    if any(set(value) - allowed for value in deps.values()):
        errors.append("unexpected axiom dependencies")
    results = benchmarks.get("results", [])
    ids = [row["id"] for row in results]
    if (benchmarks.get("status") != "pass" or len(set(ids)) != len(ids) or
            sorted(ids) != sorted(case["id"] for case in cases) or
            any(row["status"] != "pass" for row in results)):
        errors.append("missing or failed scalar benchmark checks")
    receipt = {"campaign": manifest["campaign"], "scope": manifest["scope"],
               "status": "fail" if errors else "pass", "errors": errors,
               "groups": {name: {"scope": group["scope"], "outside_scope": group["outside_scope"],
                                  "audited": sum(t in deps for t in group["theorems"]),
                                  "required": len(group["theorems"]),
                                  "status": "not_certified" if errors else "checked_analytical_scope"}
                          for name, group in groups.items()}}
    (output / "campaign-l2-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))
    return int(bool(errors))


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
