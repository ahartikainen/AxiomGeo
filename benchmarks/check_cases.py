"""Independent scalar checks of the initial benchmark fixtures; not Lean/native certification."""
import json
import math
import cmath
from fractions import Fraction
from pathlib import Path
import sys
from offline_l2_018 import verify as verify_offline_018
from offline_l2_019 import verify as verify_offline_019
from offline_l2_020 import verify as verify_offline_020


def check(a, b):
    if not math.isclose(a, b, rel_tol=1e-12, abs_tol=1e-15):
        raise ValueError(f"mismatch: {a} versus {b}")


def verify(case):
    if case["id"].startswith("OFF20-"):
        return verify_offline_020(case)
    if case["id"].startswith("OFF19-"):
        return verify_offline_019(case)
    if case["id"].startswith("OFF18-"):
        return verify_offline_018(case)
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
        case "GEO-001":
            a, b = p["points"]
            shift = p["shift"]
            transform = lambda v: [-v[1]+shift[0], v[0]+shift[1], v[2]+shift[2]]
            check(math.dist(a,b)**2, case["expected_distance_squared"])
            check(math.dist(transform(a),transform(b)), math.dist(a,b))
        case "GEO-002":
            A,v,w = p["matrix"],p["v"],p["w"]
            matvec = lambda a,x: [sum(z*t for z,t in zip(row,x)) for row in a]
            check(sum(a*b for a,b in zip(matvec(A,v),w)), case["expected_dot"])
            check(sum(a*b for a,b in zip(v,matvec(list(zip(*A)),w))), case["expected_dot"])
        case "SURV-001":
            A,B,M,N = (p[k] for k in "ABMN")
            def response(a,b,m,n):
                phi = lambda x: p["rho"]/(2*math.pi)*(1/math.dist(a,x)-1/math.dist(b,x))
                return phi(m)-phi(n)
            assert len({tuple(a) for a in (A,B,M,N)}) == 4
            assert len({a[2] for a in (A,B,M,N)}) == 1
            check(response(A,B,M,N), response(M,N,A,B))
            shift = lambda x: [x[0]+4,x[1]-2,x[2]+9]
            check(response(A,B,M,N), response(*map(shift,(A,B,M,N))))
        case "SURV-002":
            y = p["values"]
            d = lambda x: [b-a for a,b in zip(x,x[1:])]
            assert d(y) == case["expected_differences"] == d([a+p["offset"] for a in y])
            assert p["offset"] != 0
        case "NOISE-001":
            y,m,w,s,b = (p[k] for k in ("y","m","precision","scale","offset"))
            check(w*(y-m)**2/2, case["expected_loss"])
            check((w/s**2)*((s*y+b)-(s*m+b))**2/2, case["expected_loss"])
        case "NOISE-002":
            check(p["va"]+p["vb"]-2*p["cov"], case["expected_variance"])
        case "NOISE-003":
            mean,k = p["mean"],p["count"]
            pmf = lambda k: math.exp(-mean)*mean**k/math.factorial(k)
            check(pmf(0),case["expected_zero_probability"])
            check(pmf(k+1)*(k+1), pmf(k)*mean)
            check(sum(pmf(k) for k in range(60)),1)
        case "NOISE-004":
            mean=p["mean"]
            for k, expected in zip(p["counts"],case["expected_probabilities"]):
                check(math.exp(-mean)*mean**k/math.factorial(k),expected)
        case "NOISE-005":
            t,s,a,b = (p[k] for k in ("time_a","time_b","count_a","count_b"))
            full=lambda r:t*r-a*math.log(t*r)+s*r-b*math.log(s*r)
            pooled=lambda r:(t+s)*r-(a+b)*math.log(r)
            check(full(p["rate_a"])-full(p["rate_b"]), pooled(p["rate_a"])-pooled(p["rate_b"]))
        case "LIN-001":
            rows=list(zip(p["coefficients"],p["weights"],p["observations"]))
            c=sum(w*a*a for a,w,y in rows)+p["penalty"]
            d=sum(w*a*y for a,w,y in rows)+p["penalty"]*p["prior"]
            x=d/c
            loss=lambda x: sum(w*(a*x-y)**2 for a,w,y in rows)+p["penalty"]*(x-p["prior"])**2
            check(x,case["expected_solution"])
            check(loss(p["probe"])-loss(x),case["expected_gap"])
        case "LIN-002":
            a,b,c,d,e=(p[k] for k in "abcde")
            det=a*c-b*b
            assert a>0 and det>0
            x,y=(c*d-b*e)/det,(a*e-b*d)/det
            check(x,case["expected_solution"][0]);check(y,case["expected_solution"][1])
            loss=lambda x,y:a*x*x+2*b*x*y+c*y*y-2*d*x-2*e*y
            check(loss(*p["probe"])-loss(x,y),case["expected_gap"])
        case "LIN-003":
            v,n=p["model"],p["null"]
            assert any(n)
            matvec=lambda v:[sum(x*y for x,y in zip(row,v)) for row in p["matrix"]]
            assert matvec(v)==case["expected_observation"]==matvec([a+b for a,b in zip(v,n)])
        case "LIN-004":
            rows=p["rows"]
            t=lambda rows:(sum(a*a*w for a,w,y in rows),sum(a*y*w for a,w,y in rows))
            assert t(rows)==(case["expected_curvature"],case["expected_rhs"])
            assert t(rows)==tuple(a+b for a,b in zip(t(rows[:p["split"]]),t(rows[p["split"]:])))
        case "EXACT-001" | "EXACT-002":
            g,b,y=map(Fraction,(p["gain"],p["offset"],p["observation"]))
            got=(y-b)/g if g else None
            assert got==(None if case["expected"] is None else Fraction(case["expected"]))
            if got is not None:
                assert g*got+b==y
        case "EXACT-003" | "EXACT-004" | "EXACT-005":
            rows=[tuple(map(Fraction,row)) for row in p["rows"]]
            penalty,prior=map(Fraction,(p["penalty"],p["prior"]))
            c=sum(w*a*a for a,w,y in rows)+penalty
            d=sum(w*a*y for a,w,y in rows)+penalty*prior
            got=d/c if penalty>=0 and all(w>=0 for a,w,y in rows) and c>0 else None
            assert got==(None if case["expected"] is None else Fraction(case["expected"]))
            if got is not None:
                loss=lambda x:sum(w*(a*x-y)**2 for a,w,y in rows)+penalty*(x-prior)**2
                for dx in (Fraction(-1,7),Fraction(3,5)):
                    assert loss(got+dx)-loss(got)==c*dx*dx
        case "BIS-001" | "BIS-002" | "BIS-003" | "BIS-004":
            lo,hi,a,b=map(Fraction,(p["lo"],p["hi"],p["slope"],p["intercept"]))
            f=lambda x:a*x+b
            width=hi-lo
            if lo>hi or f(lo)>0 or f(hi)<0:
                assert case["expected"] is None
            else:
                for _ in range(p["steps"]):
                    m=(lo+hi)/2
                    if f(m)<=0: lo=m
                    else: hi=m
                    assert f(lo)<=0<=f(hi)
                assert (lo,hi)==tuple(map(Fraction,case["expected"]))
                assert hi-lo==width/2**p["steps"]
                root=-b/a
                assert lo<=root<=hi and abs((lo+hi)/2-root)<=(hi-lo)/2
        case "CAL-004":
            g,b,gh,bh,x,e=(p[k] for k in ("true_gain","true_bias","estimated_gain","estimated_bias","x","noise"))
            error=(g*x+b+e-bh)/gh-x
            bound=(abs(g-gh)*abs(x)+abs(b-bh)+abs(e))/abs(gh)
            check(error,case["expected_error"])
            check(bound,case["expected_bound"])
            assert abs(error)<=bound
        case "LIN-005":
            rows=list(zip(p["coefficients"],p["weights"],p["observations"]))
            c=sum(w*a*a for a,w,y in rows)+p["penalty"]
            d=sum(w*a*y for a,w,y in rows)+p["penalty"]*p["prior"]
            x=d/c
            loss=lambda x:sum(w*(a*x-y)**2 for a,w,y in rows)+p["penalty"]*(x-p["prior"])**2
            ratio=math.exp(-(loss(p["probe"])-loss(x))/2)
            check(ratio,case["expected_ratio"])
            check(ratio,math.exp(-c*(p["probe"]-x)**2/2))
        case "POT-001":
            k,r=p["k"],p["r"]
            potential=lambda r:k/r
            step=1e-5*r
            field=-(potential(r+step)-potential(r-step))/(2*step)
            assert math.isclose(field,case["expected_field"],rel_tol=1e-8)
            check(r*r*(k/r**2),case["expected_flux"])
        case "POT-002":
            rho,I,r,x=(p[k] for k in ("rho","current","radius","offset"))
            k=rho*I/(2*math.pi)
            phi=lambda z:k/math.hypot(x,z)
            check(2*math.pi*r*r/rho*(k/r**2),case["expected_flux"])
            check((phi(1e-5)-phi(-1e-5))/(2e-5),case["expected_normal_derivative"])
        case "POT-003":
            k,R=p["k"],p["radius"]
            inside=lambda r:k*(r*r-3*R*R)/(2*R**3)
            outside=lambda r:-k/r
            check(inside(R),case["expected_potential"])
            check(outside(R),case["expected_potential"])
            step=1e-6*R
            for derivative in ((inside(R)-inside(R-step))/step,
                               (outside(R+step)-outside(R))/step):
                assert math.isclose(derivative,case["expected_gradient"],rel_tol=2e-6)
        case "POT-004":
            k,R,r=p["k"],p["radius"],p["r"]
            grad=lambda r:k*r/R**3
            flux=lambda r:r*r*grad(r)
            step=1e-5*r
            source=(flux(r+step)-flux(r-step))/(2*step*r*r)
            assert math.isclose(source,case["expected_source"],rel_tol=1e-8)
            check(grad(0),0)
        case "POT-005":
            k,x,z=p["k"],p["x"],p["depth"]
            phi=lambda z:-k/math.hypot(x,z)
            step=1e-5*z
            derivative=(phi(z+step)-phi(z-step))/(2*step)
            assert math.isclose(derivative,case["expected_anomaly"],rel_tol=1e-8)
        case "RAY-001" | "RAY-002" | "RAY-003":
            su,sl,h=p["p"],p["q"],p["depth"]
            angle=math.asin(sl/su)
            leg=h*math.tan(angle)
            onset=2*leg
            intercept=2*su*h*math.cos(angle)
            if case["id"]=="RAY-003":
                cross=intercept/(su-sl)
                check(cross,case["expected_crossover"])
                check(onset,case["expected_onset"])
                assert p["short_offset"]<onset<cross
                check(su*cross,sl*cross+intercept)
            else:
                x=p["offset"]
                assert x>=onset
                travel=lambda a,b:su*math.hypot(h,a)+sl*(x-a-b)+su*math.hypot(h,b)
                check(travel(leg,leg),case["expected_time"])
                check(travel(leg,leg),sl*x+intercept)
                if case["id"]=="RAY-001":
                    check(onset,case["expected_onset"])
                else:
                    for i in range(101):
                        for j in range(101-i):
                            assert travel(x*i/100,x*j/100)>=travel(leg,leg)-1e-14
        case "EM-001" | "EM-002":
            mu,eps=p["mu"],p["eps"]
            v=1/math.sqrt(mu*eps)
            Z=math.sqrt(mu/eps)
            check(mu*eps*v*v,1)
            check(mu*v,Z)
            if case["id"]=="EM-001":
                check(v,case["expected_speed"])
                check(Z,case["expected_impedance"])
            else:
                z,t,w=p["z"],p["t"],p["omega"]
                E=lambda z,t:math.sin(w*(t-z/v))
                H=lambda z,t:E(z,t)/Z
                d=1e-5
                dz=lambda F:(F(z+d,t)-F(z-d,t))/(2*d)
                dt=lambda F:(F(z,t+d)-F(z,t-d))/(2*d)
                for residual in (dz(E)+mu*dt(H),dz(H)+eps*dt(E)):
                    assert abs(residual-case["expected_residual"])<1e-8
        case "EM-003" | "EM-004":
            Z1,Z2=p["Z1"],p["Z2"]
            # Independently solve the continuity equations using admittances.
            Y1,Y2=1/Z1,1/Z2
            t=2*Y1/(Y1+Y2)
            r=t-1
            check(r,case["expected_reflection"])
            check(t,case["expected_transmission"])
            check((1-r)*Y1,t*Y2)
            check(r*r+t*t*Y2/Y1,1)
        case "EM-005":
            mu,m,r=p["mu"],p["moment"],p["r"]
            phi=lambda r:mu*m/(4*math.pi*r*r)
            step=1e-5*r
            derivative=-(phi(r+step)-phi(r-step))/(2*step)
            assert math.isclose(derivative,case["expected_field"],rel_tol=1e-8)
        case "DEC-001":
            n,k,t=p["initial"],p["rate"],p["t"]
            f=lambda t:n*math.exp(-k*t)
            removed=lambda t:n-f(t)
            step=1e-5
            check(f(t),case["expected_population"])
            assert math.isclose((f(t+step)-f(t-step))/(2*step),-k*f(t),rel_tol=1e-8)
            assert math.isclose((removed(t+step)-removed(t-step))/(2*step),k*f(t),rel_tol=1e-8)
            check(f(t)+removed(t),n)
        case "DEC-002":
            n,a,b,x,y=(p[k] for k in ("incident","a","b","x","y"))
            first=n*math.exp(-a*x)
            second=first*math.exp(-b*y)
            check(second,case["expected_transmitted"])
            check(second,n*math.exp(-(a*x+b*y)))
            assert 0<=second<=first<=n
        case "DEC-003":
            for mean in p["means"]:
                prob=math.exp(-mean)
                probs=[prob]
                for k in range(1,501):
                    prob*=mean/k
                    probs.append(prob)
                assert all(x>=0 for x in probs)
                check(math.fsum(probs),case["expected_mass"])
                check(math.fsum(k*x for k,x in enumerate(probs)),mean)
        case "LAY-001" | "LAY-002" | "LAY-003":
            h1, h2 = map(Fraction, p["h"])
            r1, r2 = map(Fraction, p["rho"])
            assert min(h1, h2, r1, r2) > 0
            # Independently integrate voltage drop and tangential current
            # density in each uniform slab, then infer bulk resistivity.
            H = h1+h2
            j, e = Fraction(p["j"]), Fraction(p["e"])
            drop = h1*r1*j+h2*r2*j
            current = h1*e/r1+h2*e/r2
            perp = drop/(j*H)
            tang = e*H/current
            assert perp == Fraction(case["expected_perpendicular"])
            assert tang == Fraction(case["expected_tangential"])
            assert drop == Fraction(case["expected_drop"])
            assert current == Fraction(case["expected_sheet_current"])
            assert min(r1, r2) <= tang <= perp <= max(r1, r2)
            assert (h1*r1+h2*r2)*(h1/r1+h2/r2)-H**2 == h1*h2*(r1-r2)**2/(r1*r2)
        case "LAY-004":
            h = list(map(Fraction, p["h"]))
            slow = list(map(Fraction, p["p"]))
            scale = Fraction(p["scale"])
            # Time is independently calculated using thickness / velocity.
            v = [1/s for s in slow]
            t = sum(d/speed for d, speed in zip(h, v))
            assert t == Fraction(case["expected_time"])
            assert 2*t == Fraction(case["expected_round_trip"])
            assert sum(scale*d/(scale*speed) for d,speed in zip(h,v)) == t
            assert (t-sum(h)*slow[1])/(slow[0]-slow[1]) == Fraction(case["expected_h1"])
        case "CON-001" | "CON-002" | "CON-003" | "CON-004" | "CON-005" | "CON-006":
            k = {int(l): Fraction(w) for l,w in p["kernel"].items()}
            x = list(map(Fraction,p["x"]))
            m = len(p["y"]) if "y" in p else p["m"]
            # Scatter each shifted kernel tap onto the output window,
            # independently of Lean's gather-style finite sum.
            def scatter(kernel, samples, size):
                out = [Fraction(0) for _ in range(size)]
                for j, value in enumerate(samples):
                    for l, w in kernel.items():
                        i = j+l
                        if 0 <= i < size:
                            out[i] += w*value
                return out
            out = scatter(k,x,m)
            if "expected" in case:
                assert out == list(map(Fraction,case["expected"]))
            elif "y" in p:
                y = list(map(Fraction,p["y"]))
                adj = scatter({-l:w for l,w in k.items()},y,len(x))
                lhs = sum(a*b for a,b in zip(out,y))
                rhs = sum(a*b for a,b in zip(x,adj))
                assert lhs == rhs == Fraction(case["expected_dot"])
            else:
                v = list(map(Fraction,p["v"]))
                assert any(v)
                perturbed = [a+b for a,b in zip(x,v)]
                assert scatter(k,perturbed,m) == out == list(map(Fraction,case["expected_measurement"]))
                assert Fraction(p["penalty"])*sum(z*z for z in v) == Fraction(case["expected_penalty"])
        case "QUAD-001" | "QUAD-002" | "QUAD-003" | "QUAD-004" | "QUAD-005" | "QUAD-006":
            a,b,L = (Fraction(p[z]) for z in ("a","b","L"))
            if a>b or L<0:
                assert case.get("expected_reject") is True
            else:
                assert not case.get("expected_reject",False)
                c0,c1,c2 = map(Fraction,p["coeff"])
                f = lambda t: c0+c1*t+c2*t*t
                antiderivative = lambda t: c0*t+c1*t*t/2+c2*t*t*t/3
                # The derivative is affine, so the endpoint maximum is a
                # rigorous Lipschitz bound for this benchmark polynomial.
                assert max(abs(c1+2*c2*a),abs(c1+2*c2*b)) <= L
                exact = antiderivative(b)-antiderivative(a)
                mid = (a+b)/2
                estimate = (b-a)*f(mid)
                radius = L*(b-a)**2/2
                assert estimate == Fraction(case["expected_value"])
                assert radius == Fraction(case["expected_radius"])
                assert exact == Fraction(case["expected_integral"])
                assert abs(exact-estimate) <= radius
        case "LIN2-001" | "LIN2-002" | "LIN2-003" | "LIN2-004":
            A = [list(map(Fraction,row)) for row in p["A"]]
            rhs = list(map(Fraction,p["rhs"]))
            a,b = A[0]; c,d = A[1]
            # Independent exact Gaussian elimination with row pivoting,
            # rather than the determinant formula in the Lean reference.
            rows = [A[0]+[rhs[0]], A[1]+[rhs[1]]]
            if rows[0][0] == 0:
                rows.reverse()
            if rows[0][0] == 0:
                result = None
            else:
                factor = rows[1][0]/rows[0][0]
                rows[1] = [z-factor*w for z,w in zip(rows[1],rows[0])]
                if rows[1][1] == 0:
                    result = None
                else:
                    v = rows[1][2]/rows[1][1]
                    u = (rows[0][2]-rows[0][1]*v)/rows[0][0]
                    result = [u,v]
            if result is None:
                assert case.get("expected_reject") is True
            else:
                assert result == list(map(Fraction,case["expected_solution"]))
                x,y = map(Fraction,p["candidate"])
                u,v = result
                r = a*x+b*y-rhs[0]
                s = c*x+d*y-rhs[1]
                det = abs(a*d-b*c)
                assert abs(x-u) <= (abs(d)*abs(r)+abs(b)*abs(s))/det
                assert abs(y-v) <= (abs(c)*abs(r)+abs(a)*abs(s))/det
        case "L2-ADJOINT-001":
            A = [list(map(Fraction, r)) for r in p["A"]]
            x, y = list(map(Fraction,p["x"])),list(map(Fraction,p["y"]))
            ax = [sum(a*b for a,b in zip(row,x)) for row in A]
            aty = [sum(a*b for a,b in zip(col,y)) for col in zip(*A)]
            e = case["expected"]
            assert ax == e["Ax"] and aty == e["ATy"]
            assert sum(a*b for a,b in zip(ax,y)) == sum(a*b for a,b in zip(x,aty)) == e["pairing"]
            assert sum(v*v for v in ax) == e["energy"]
        case "L2-RIDGE-001":
            A,w,y,lam,prior,u,v = (p[k] for k in ("A","w","y","lam","prior","solution","candidate"))
            def loss(x):
                return sum(wi*(sum(a*b for a,b in zip(row,x))-yi)**2 for row,wi,yi in zip(A,w,y))+lam*sum((a-b)**2 for a,b in zip(x,prior))
            r = [sum(a*b for a,b in zip(row,u))-yi for row,yi in zip(A,y)]
            assert [sum(a*wi*ri for a,wi,ri in zip(col,w,r))+lam*(uj-pj) for col,uj,pj in zip(zip(*A),u,prior)] == [0]*len(u)
            assert loss(u) == case["expected"]["minimum"]
            assert loss(v)-loss(u) == case["expected"]["gap"]
        case "L2-GRAPH-001":
            u = p["u"]; edges = p["edges"]
            grad = [u[h]-u[t] for t,h in edges]
            flux = [a*b for a,b in zip(p["weights"],grad)]
            div = [0]*len(u)
            for (t,h),f in zip(edges,flux):
                div[t] -= f; div[h] += f
            e = case["expected"]
            assert grad == e["gradient"] and div == e["divergence"] and sum(div) == 0
            assert sum(a*b for a,b in zip(u,div)) == sum(a*b for a,b in zip(grad,flux)) == e["energy"]
        case "L2-BAYES-001":
            prior = list(map(Fraction,p["prior"]))
            weights = [a*b for a,b in zip(prior,p["likelihood"])]
            evidence = sum(weights); posterior = [w/evidence for w in weights]
            e = case["expected"]
            assert evidence == Fraction(e["evidence"]) and posterior == list(map(Fraction,e["posterior"]))
            assert sum(posterior) == 1 and sum(a*b for a,b in zip(posterior,p["feature"])) == e["mean"]
        case "L2-POISSON-001":
            mean = p["mean"]; mass = math.exp(-mean); vals = []
            for n in range(p["terms"]):
                vals.append(mass); mass *= mean/(n+1)
            e = case["expected"]
            check(math.fsum(vals),1)
            check(math.fsum(n*v for n,v in enumerate(vals)),e["first"])
            check(math.fsum(n*n*v for n,v in enumerate(vals)),e["second"])
            check(math.fsum(n*(n-1)*v for n,v in enumerate(vals)),e["factorial_second"])
            check(math.fsum((n-mean)**2*v for n,v in enumerate(vals)),e["variance"])
        case "L2-BALL-001":
            a,r,b,s = (Fraction(p[k]) for k in ("centre_a","radius_a","centre_b","radius_b"))
            corners = [x*y for x in (a-r,a+r) for y in (b-s,b+s)]
            e = case["expected"]; centre = Fraction(e["product_centre"]); radius = Fraction(e["radius"])
            assert centre == a*b and radius == abs(a)*s+abs(b)*r+r*s
            assert min(corners) == Fraction(e["exact_low"]) and max(corners) == Fraction(e["exact_high"])
            assert all(centre-radius <= v <= centre+radius for v in corners)
        case "L2-SERIES-001":
            h,k = list(map(Fraction,p["thickness"])),list(map(Fraction,p["conductivity"]))
            e = case["expected"]
            # Prescribed independent layer drops must all give the same flux.
            drops = list(map(Fraction,e["layer_drops"]))
            currents = [ki*di/hi for ki,di,hi in zip(k,drops,h)]
            assert sum(drops) == p["drop"] and all(j == e["flux"] for j in currents)
            assert sum(hi/ki for hi,ki in zip(h,k)) == e["resistance"]
            assert sum(j*d for j,d in zip(currents,drops)) == e["dissipation"]
        case "L2-MOVEOUT-001" | "L2-MOVEOUT-002":
            x1,x2 = p["offsets"]
            t1,t2 = [2*p["p"]*math.hypot(p["depth"],x) for x in (x1,x2)]
            e = case["expected"]
            check(t1,e["times"][0]);check(t2,e["times"][1])
            if x1*x1 == x2*x2:
                assert not e["identifiable"] and t1 == t2
            else:
                m = (t2*t2-t1*t1)/(x2*x2-x1*x1)
                check(m/4,e["p_squared"]);check((t1*t1-m*x1*x1)/m,e["z_squared"])
        case "L2-DEADTIME-001":
            tau=Fraction(p["tau"]);e=case["expected"];rs=list(map(Fraction,e["recorded"]))
            assert all(r*(1+tau*v)==v for r,v in zip(rs,p["rates"]))
            recovered=[r/(1-tau*r) for r in rs]
            assert recovered==e["corrected"] and all(0<=tau*r<1 for r in rs)
            assert abs(recovered[1]-recovered[0])>=abs(rs[1]-rs[0])
        case "L2-NMR-001":
            eq,initial,rate,t,s=(p[k] for k in ("equilibrium","initial","rate","t","s"))
            f=lambda x,dt:eq+(x-eq)*math.exp(-rate*dt)
            check(f(initial,math.log(2)/rate),case["expected"]["null"])
            check(f(f(initial,t),s),case["expected"]["combined"])
            check(f(initial,t+s),case["expected"]["combined"])
        case "L2-ACOUSTIC-001":
            z1,z2=Fraction(p["Z1"]),Fraction(p["Z2"]);e=case["expected"]
            r,t=Fraction(e["reflection"]),Fraction(e["transmission"])
            assert 1+r==t and (1-r)/z1==t/z2
            assert r*r+z1*t*t/z2==e["power"]
        case "L2-ARCHIE-001":
            pairs=[list(map(Fraction,ps)) for ps in p["pairs"]]
            assert pairs[0]!=pairs[1] and all(0<q<=1 for ps in pairs for q in ps)
            assert all(p["a"]*p["water"]/(phi*sat)**2==case["expected"]["rho"] for phi,sat in pairs)
        case "L2-DEBYE-001":
            z=1/(1+1j*p["u"]);e=case["expected"]
            check(z.real,float(Fraction(e["real"])));check(z.imag,float(Fraction(e["imag"])));check(abs(z)**2,float(Fraction(e["power"])))
        case "L2-HEAT-001" | "L2-HEAT-002":
            r=Fraction(p["r"]);e=case["expected"]
            def step(x):return x[1]+r*(x[0]-2*x[1]+x[2])
            value=step(p["samples"]);assert value==Fraction(e["update"])
            if e.get("valid_cfl") is False:
                assert 2*r>1 and value<min(p["samples"])
            else:
                assert 0<=2*r<=1 and min(p["samples"])<=value<=max(p["samples"])
                other=step(p["perturbed"]);assert other==e["perturbed_update"]
                assert abs(value-other)<=e["error_bound"]==max(abs(a-b) for a,b in zip(p["samples"],p["perturbed"]))
        case "L2-EULER-001":
            e=case["expected"]
            for x,y in ((p["initial"],e["update"]),(p["perturbed"],e["perturbed_update"])):
                assert y==x-p["q"]*y
            assert abs(e["update"]-e["perturbed_update"])<=abs(p["initial"]-p["perturbed"])
        case "L2-GAUSS-001":
            b,R,n=p["b"],p["radius"],p["panels"]
            f=lambda x:math.exp(-b*x*x)*math.sqrt(b/math.pi)
            h=2*R/n; values=[f(-R+i*h) for i in range(n+1)]
            estimate=h/3*(values[0]+values[-1]+4*math.fsum(values[1:-1:2])+2*math.fsum(values[2:-1:2]))
            check(estimate,case["expected"]["integral"])
        case "L2-CAL-001":
            e=case["expected"]
            vals=[p["b"]+p["g"]*x+Fraction(p["c"])*x*x for x in p["inputs"]]
            assert vals==list(map(Fraction,e["response"])) and vals[0]<vals[1]
            assert [min(x,p["limit"]) for x in p["clipped_inputs"]]==e["clipped"]
            clk=[p["clock_gain"]*t+p["clock_offset"] for t in p["times"]]
            assert Fraction(clk[0]-clk[1],p["clock_gain"])==e["time_difference"]
        case "L2-SIGNAL-001":
            w=list(map(Fraction,p["w"]));x=p["x"];e=case["expected"]
            mean=lambda x:sum(a*b for a,b in zip(w,x))
            assert sum(w)==1 and min(w)>=0 and mean(x)==e["average"]
            corrected=[z-mean(x) for z in x];assert corrected==e["demeaned"] and mean(corrected)==0
            assert abs(mean(x)-mean(p["perturbed"]))<=e["error_bound"]
        case "L2-DFT-001":
            x=p["x"];N=len(x);e=case["expected"]
            spec=[sum(v*cmath.exp(-2j*math.pi*j*k/N) for j,v in enumerate(x)) for k in range(N)]
            assert all(abs(z-complex(*v))<1e-10 for z,v in zip(spec,e["spectrum"]))
            reconstructed=[sum(v*cmath.exp(2j*math.pi*j*k/N) for k,v in enumerate(spec))/N for j in range(N)]
            assert all(abs(a-b)<1e-10 for a,b in zip(x,reconstructed))
        case "L2-VECTOR-001":
            pt=p["point"];e=case["expected"]
            f=lambda x:p["k"]/math.sqrt(sum(t*t for t in x))
            for i,expected in enumerate(e["gradient"]):
                a=pt[:];b=pt[:];a[i]+=1e-5;b[i]-=1e-5
                assert math.isclose((f(a)-f(b))/2e-5,float(Fraction(expected)),rel_tol=1e-8)
            r,m=p["dipole_radius"],p["moment"]
            assert Fraction(2*m,r**3)==Fraction(e["axial"]) and Fraction(-m,r**3)==Fraction(e["equatorial"])
        case "L2-OBS-001":
            e=case["expected"];A,B,x,y,b=p["A"],p["B"],p["x"],p["y"],p["background"]
            matvec=lambda M,v:[sum(a*t for a,t in zip(row,v)) for row in M]
            AB=[[sum(a*t for a,t in zip(row,col)) for col in zip(*A)] for row in B]
            assert AB==e["composed"] and matvec(AB,x)==matvec(B,matvec(A,x))==e["forward"]
            masked=[v if m else 0 for m,v in zip(p["mask"],matvec(A,x))];assert masked==e["masked"]
            first=[a+c for a,c in zip(matvec(A,x),b)];second=[a+c for a,c in zip(matvec(A,y),b)]
            assert matvec(B,[a-c for a,c in zip(first,second)])==e["difference"]==matvec(AB,[a-c for a,c in zip(x,y)])
        case "L2-COV-001":
            A,s=p["A"],p["variance"];e=case["expected"]
            C=[[sum(v*a*b for v,a,b in zip(s,row,col)) for col in A] for row in A]
            assert C==e["covariance"] and C==list(map(list,zip(*C)))
            for w,target in ((p["contrast"],e["variance"]),(p["null_contrast"],e["null_variance"])):
                direct=sum(w[i]*C[i][j]*w[j] for i in range(len(w)) for j in range(len(w)))
                factors=[sum(a*b for a,b in zip(col,w)) for col in zip(*A)]
                assert direct==sum(v*a*a for v,a in zip(s,factors))==target
        case "L2-BOX-001" | "L2-BOX-002":
            e=case["expected"];lo,hi,x,u,w=p["lo"],p["hi"],p["x"],p["u"],p["weights"]
            z=[max(a,min(b,c)) for a,b,c in zip(lo,hi,x)]
            assert z==e["projected"] and all(a<=c<=b for a,b,c in zip(lo,hi,z))
            loss=lambda v:sum(a*(b-c)**2 for a,b,c in zip(w,v,x))
            assert loss(z)==e["minimum_loss"] and loss(u)==e["competitor_loss"]
            assert loss(u)-loss(z)>=sum(a*(b-c)**2 for a,b,c in zip(w,u,z))
        case "L2-QUAD-001" | "L2-QUAD-002":
            e=case["expected"];x=list(map(Fraction,p["endpoints"]));L=list(map(Fraction,p["L"]))
            intervals=list(zip(x,x[1:]));assert all(a<=b and l>=2*max(abs(a),abs(b)) for (a,b),l in zip(intervals,L))
            estimate=sum((b-a)*((a+b)/2)**2 for a,b in intervals)
            integral=(x[-1]**3-x[0]**3)/3
            radius=sum(l*(b-a)**2/2 for (a,b),l in zip(intervals,L))
            assert estimate==Fraction(e["estimate"]) and integral==Fraction(e["integral"]) and radius==Fraction(e["radius"])
            assert abs(integral-estimate)<=radius
        case "L2-RAY-001":
            e=case["expected"];s=list(map(Fraction,p["slowness"]));t=list(map(Fraction,p["alternative"]));A=p["lengths"]
            assert s!=t and all(v>0 for v in s+t)
            travel=lambda u:[sum(a*b for a,b in zip(row,u)) for row in A]
            assert travel(s)==travel(t)==list(map(Fraction,e["times"]))
            assert travel([1]*len(s))==list(map(Fraction,e["homogeneous_times"]))
        case "L2-MT-001" | "L2-MT-002":
            e=case["expected"];mu,w,rho=p["mu"],p["omega"],p["rho"]
            Z=cmath.sqrt(1j*mu*w*rho);delta=math.sqrt(2*rho/(mu*w))
            assert Z.real>0 and Z.imag>0 and abs(Z**2-1j*mu*w*rho)<1e-10
            check(abs(Z)**2/(mu*w),rho);check(delta,e["skin_depth"])
            if "real" in e:
                check(Z.real,e["real"]);check(Z.imag,e["imag"]);check(abs(Z)**2,e["magnitude_squared"])
        case "L2-SLAB-001":
            e=case["expected"];G,rho,h=p["G"],p["rho"],p["half_thickness"]
            inner=lambda z:2*math.pi*G*rho*z*z;outer=lambda z:4*math.pi*G*rho*h*z-2*math.pi*G*rho*h*h
            check(inner(h)/math.pi,e["surface_potential_over_pi"]);check(inner(h),outer(h))
            d=lambda f,z:(f(z+1e-5)-f(z-1e-5))/2e-5
            assert math.isclose(d(inner,h)/math.pi,e["surface_field_over_pi"],rel_tol=1e-9)
            assert math.isclose(d(outer,h)/math.pi,e["surface_field_over_pi"],rel_tol=1e-9)
            check(4*G*rho,e["interior_source_over_pi"])
            check(2*rho*h,2*p["rho_alt"]*p["half_thickness_alt"])
            assert rho!=p["rho_alt"] and h!=p["half_thickness_alt"]
        case "L2-BACKEM-001":
            e=case["expected"];mu,eps,z,t=p["mu"],p["eps"],p["z"],p["t"]
            v=1/math.sqrt(mu*eps);Z=mu*v;check(v,e["speed"]);check(Z,e["impedance"])
            E=lambda z,t:math.sin(t+z/v);H=lambda z,t:-E(z,t)/Z
            d=1e-5
            dz=lambda f:(f(z+d,t)-f(z-d,t))/(2*d)
            dt=lambda f:(f(z,t+d)-f(z,t-d))/(2*d)
            assert math.isclose(dz(E),-mu*dt(H),rel_tol=1e-9)
            assert math.isclose(dz(H),-eps*dt(E),rel_tol=1e-9)
        case "L2-EXCHANGE-001" | "L2-EXCHANGE-002":
            e=case["expected"];c1,c2=p["capacity"];u,v=map(Fraction,p["initial"]);k=p["k"]
            amount=k*(u-v);new=[(c1*u-amount)/c1,(c2*v+amount)/c2]
            assert new==list(map(Fraction,e["update"])) and c1*new[0]+c2*new[1]==c1*u+c2*v==e["total"]
            if e["valid_step"]:
                assert all(min(u,v)<=a<=max(u,v) for a in new) and abs(new[0]-new[1])<=abs(u-v)
            else:
                assert k>min(c1,c2) and min(new)<min(u,v)
        case "L2-CHAIN-001" | "L2-CHAIN-002":
            e=case["expected"];p0,d0,t=p["p0"],p["d0"],p["t"];l=p["parent_rate_ln2"]*math.log(2);m=p["daughter_rate_ln2"]*math.log(2)
            P=lambda t:p0*math.exp(-l*t)
            D=lambda t:d0*math.exp(-m*t)+l*p0/(m-l)*(math.exp(-l*t)-math.exp(-m*t))
            check(P(0),p0);check(D(0),d0);check(P(t),e["parent"]);check(D(t),e["daughter"]);check(p0+d0-P(t)-D(t),e["removed"])
            assert math.isclose((D(t+1e-5)-D(t-1e-5))/2e-5,l*P(t)-m*D(t),rel_tol=1e-8,abs_tol=1e-8)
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
    print(json.dumps({"status": "pass" if passed else "fail", "scope": "scalar_and_exact_rational_fixture_check", "results": results}, indent=2))
    return int(not passed)


if __name__ == "__main__":
    sys.exit(main())
