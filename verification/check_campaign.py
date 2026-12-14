"""Fail closed on incomplete L2/L3 evidence; certify only the stated scopes."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def verify(output: Path, root: Path = ROOT):
    l2 = load(root / "verification/campaign-l2.json")
    l3 = load(root / "verification/campaign-l3.json")
    expected = load(root / "verification/theorems.json")
    cases = load(root / "benchmarks/cases.json")["cases"]
    audits = load(output / "axiom-receipt.json")
    benchmarks = load(output / "benchmark-receipt.json")
    manifests = (l2, l3)
    declared = [name for m in manifests for group in m["groups"].values()
                for name in group["theorems"]]
    errors = []
    if (len(set(expected)) != len(expected) or len(set(declared)) != len(declared)
            or sorted(declared) != sorted(expected)):
        errors.append("L2 and L3 manifests must partition the entire theorem manifest")
    if not all(m["groups"] and all(g["theorems"] and g["scope"] and g["outside_scope"]
                                  for g in m["groups"].values()) for m in manifests):
        errors.append("missing or empty proof group or scope")
    deps = audits.get("dependencies", {})
    if (audits.get("status") != "pass" or audits.get("failures") or
            set(deps) != set(expected) or audits.get("audited") != len(expected) or
            audits.get("expected") != len(expected)):
        errors.append("missing or failed full axiom audit")
    if any(not isinstance(value, list) or set(value) - ALLOWED for value in deps.values()):
        errors.append("unexpected axiom dependencies")
    results = benchmarks.get("results", [])
    ids = [row["id"] for row in results]
    if (benchmarks.get("status") != "pass" or len(set(ids)) != len(ids) or
            sorted(ids) != sorted(case["id"] for case in cases) or
            any(row["status"] != "pass" for row in results)):
        errors.append("missing or failed benchmark checks")
    # L3 cannot pass if its prerequisite campaign is missing, incomplete, or
    # has a changed identity. Keep both receipts available on a failed gate.
    l3_errors = []
    if l3.get("requires_l2_campaign") != l2["campaign"]:
        l3_errors.append("L3 prerequisite campaign mismatch")
    for name, group in l3["groups"].items():
        required = group.get("requires_l2_groups", [])
        if not required or not set(required) <= set(l2["groups"]):
            l3_errors.append(f"{name}: invalid L2 prerequisites")
    receipts = []
    for level, manifest, current_errors in [("l2", l2, errors), ("l3", l3, errors+l3_errors)]:
        receipt = {
            "campaign": manifest["campaign"], "scope": manifest["scope"],
            "status": "fail" if current_errors else "pass", "errors": current_errors,
            "groups": {name: {"scope": group["scope"], "outside_scope": group["outside_scope"],
                              "audited": sum(t in deps for t in group["theorems"]),
                              "required": len(group["theorems"]),
                              "status": "not_certified" if current_errors else "checked_scope",
                              **({"requires_l2_groups": group["requires_l2_groups"]}
                                 if "requires_l2_groups" in group else {})}
                       for name, group in manifest["groups"].items()}}
        if level == "l3":
            receipt["requires_l2_campaign"] = l3.get("requires_l2_campaign")
            receipt["l2_status"] = receipts[0]["status"]
        (output / f"campaign-{level}-receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
        receipts.append(receipt)
    return receipts


def main(output: Path) -> int:
    receipts = verify(output)
    for receipt in receipts:
        print(json.dumps(receipt, indent=2))
    return int(any(receipt["status"] != "pass" for receipt in receipts))


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
