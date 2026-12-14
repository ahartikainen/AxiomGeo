"""Independent scalar checks of the initial benchmark fixtures; not Lean/native certification."""
import json
import math
from pathlib import Path
import sys


def check(a, b):
    if not math.isclose(a, b, rel_tol=1e-12, abs_tol=1e-15):
        raise ValueError(f"mismatch: {a} versus {b}")


def verify(case):
    p = case["parameters"]
    match case["id"]:
        case "UNITS-001":
            check(p["value"] * p["scale_to_si"], case["expected_si"])
        case "CAL-001":
            y = p["input"] * p["gain"] + p["offset"]
            check(y, case["expected_observation"])
            check((y - p["offset"]) / p["gain"], case["expected_recovery"])
        case "DC-001":
            a = p["spacing_m"]
            # Independently sum four point-electrode potentials for a unit current.
            k = p["resistivity_ohm_m"] / (2 * math.pi)
            vm = k / a - k / (2 * a)
            vn = k / (2 * a) - k / a
            check((vm - vn) * 2 * math.pi * a, case["expected_resistivity_ohm_m"])
        case "GRAV-001":
            z = p["depth_m"]
            ra, rb = p["radius_a_m"], p["radius_b_m"]
            if not (0 < ra < z and 0 < rb < z and ra != rb):
                raise ValueError("bad exterior-sphere witnesses")
            for x in p["offsets_m"]:
                def f(r, rho):
                    return 6.67430e-11 * (4 * math.pi * r**3 / 3) * rho * z / math.hypot(x, z)**3
                check(f(ra, p["contrast_a_kg_m3"]), f(rb, p["contrast_b_kg_m3"]))
        case "GPR-001":
            for tag in ("a", "b"):
                t = 2 * p[f"depth_{tag}_m"] / p["speed_m_s"] + p[f"time_zero_{tag}_s"]
                check(t, case["expected_arrival_s"])
            if p["depth_a_m"] == p["depth_b_m"]:
                raise ValueError("identical witnesses")
        case "RAD-001":
            check(p["initial_bq"] * math.exp(-math.log(2)), case["expected_bq"])
        case "RAD-002":
            check(p["live_time_s"] * (p["signal_count_rate_s"] + p["background_count_rate_s"]), case["expected_count_mean"])
        case "SEIS-001":
            v1, v2 = p["upper_speed_m_s"], p["lower_speed_m_s"]
            angle = math.asin(v1 / v2)
            intercept = 2 * p["depth_m"] * math.cos(angle) / v1
            check(intercept / (2 * math.sqrt(1 / v1**2 - 1 / v2**2)), case["expected_depth_m"])
        case "MAG-001":
            check(p["moment_a_A_m2"] / p["distance_a_m"]**3, p["moment_b_A_m2"] / p["distance_b_m"]**3)
            if p["distance_a_m"] == p["distance_b_m"]:
                raise ValueError("identical witnesses")
        case _:
            raise ValueError(f"unrecognized case {case['id']}")


def main():
    cases = json.loads(Path(__file__).with_name("cases.json").read_text())["cases"]
    results = []
    for case in cases:
        try:
            verify(case)
        except Exception as exc:
            results.append({"id": case["id"], "status": "fail", "error": str(exc)})
        else:
            results.append({"id": case["id"], "status": "pass"})
    passed = all(r["status"] == "pass" for r in results)
    print(json.dumps({"status": "pass" if passed else "fail", "scope": "scalar_fixture_check", "results": results}, indent=2))
    return int(not passed)


if __name__ == "__main__":
    sys.exit(main())
