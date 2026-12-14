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
        case "UNITS-002":
            check(p["celsius_a"] + 273.15, case["expected_kelvin"])
            check((p["celsius_a"] + 273.15) - (p["celsius_b"] + 273.15), case["expected_difference_kelvin"])
        case "CAL-002":
            gain = (p["y2"] - p["y1"]) / (p["x2"] - p["x1"])
            offset = p["y1"] - gain * p["x1"]
            check(gain, case["expected_gain"])
            check(offset, case["expected_offset"])
            check((p["y2"] + p["noise"] - offset) / gain - p["x2"], case["expected_input_error"])
        case "CAL-003":
            assert p["gain_a"] != p["gain_b"]
            for k in ("a", "b"):
                check(p[f"gain_{k}"] * p["x"] + p[f"offset_{k}"], case["expected"])
        case "DC-002":
            def response(A, B, M, N):
                phi = lambda x: p["rho"] * p["current"] / (2 * math.pi) * (1 / abs(x-A) - 1 / abs(x-B))
                return (phi(M) - phi(N)) / p["current"]
            A, B, M, N = (p[k] for k in "ABMN")
            R = response(A, B, M, N)
            check(R, response(M, N, A, B))
            check(R, -response(B, A, M, N))
            factor = 1 / abs(A-M) - 1 / abs(B-M) - 1 / abs(A-N) + 1 / abs(B-N)
            check(2 * math.pi * R / factor, case["expected_rho"])
        case "DC-003":
            A, B, M, N = (p[k] for k in "ABMN")
            factor = 1 / math.dist(A, M) - 1 / math.dist(B, M) - 1 / math.dist(A, N) + 1 / math.dist(B, N)
            assert p["rho_a"] != p["rho_b"]
            check(factor, 0)
        case "GRAV-002":
            assert 0 < p["radius"] < p["depth"]
            volume = 4 * math.pi * p["radius"]**3 / 3
            g = p["G"] * volume * p["rho"] / p["depth"]**2
            mass = g * p["depth"]**2 / p["G"]
            check(mass / volume, case["expected_density"])
        case "GPR-002":
            speed, t0 = p["speed"], p["time_zero"]
            a = 2 * p["depth_a"] / speed + t0
            b = 2 * p["depth_b"] / speed + t0
            check(speed * (b - a) / 2, case["expected_depth_difference"])
            check(speed * (a + p["noise"] - t0) / 2 - p["depth_a"], case["expected_depth_error"])
        case "MAG-002":
            def field(moment, distance):
                return p["mu"] * moment / (2 * math.pi * distance**3)
            B = field(p["moment"], p["distance"])
            check(B * 2 * math.pi * p["distance"]**3 / p["mu"], case["expected_moment"])
            check(B, field(p["moment"] * p["scale"]**3, p["distance"] * p["scale"]))
        case "SEIS-002":
            u, l = p["upper"], p["lower"]
            assert 0 < u < l
            intercept = 2 * p["depth"] * math.cos(math.asin(u/l)) / u
            cross = intercept / (1/u - 1/l)
            check(cross, case["expected_cross_offset"])
            check(cross/u, intercept + cross/l)
            assert cross/2/u < intercept + cross/2/l
            assert 2*cross/u > intercept + 2*cross/l
        case "RAD-003":
            observed = p["initial"] * math.exp(-p["rate"] * p["time"])
            check(-math.log(observed / p["initial"]) / p["time"], case["expected_rate"])
        case "RAD-004":
            assert p["signal_a"] != p["signal_b"]
            for k in ("a", "b"):
                total = p[f"signal_{k}"] + p[f"background_{k}"]
                check(total, case["expected_total_rate"])
                check(p["time"] * total, case["expected_mean"])
        case "INV-001":
            a, b = ([x for x in p["models"] if abs(x*x-p["target"]) <= p[k]] for k in ("tol_a", "tol_b"))
            assert a == case["expected_exact"] and b == case["expected_b"] and set(a) <= set(b)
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
