"""Independent exact/numeric fixtures for offline L2 batch 020.
These checks validate representative model consequences, not Lean proofs.
"""
from fractions import Fraction as Q
import cmath
import math


def close(a, b, tol=1e-10):
    if abs(a - b) > tol * max(1.0, abs(a), abs(b)):
        raise ValueError(f"mismatch: {a} versus {b}")


def verify(case):
    p, e = case["parameters"], case["expected"]
    match case["id"]:
        case "OFF20-SPARSE-001" | "OFF20-SPARSE-002":
            x, t = list(map(Q,p["x"])), Q(p["threshold"])
            z = [max(v-t,0)+min(v+t,0) for v in x]
            assert z == list(map(Q,e["solution"]))
            loss=lambda v,u:(u-v)**2/2+t*abs(u)
            for v,w in zip(x,z):
                for d in map(Q,[-3,-1,0,1,3]):
                    assert loss(v,w+d)-loss(v,w)>=d*d/2
        case "OFF20-TV-001":
            u,v,w,edges=p["u"],p["v"],p["weights"],p["edges"]
            tv=lambda x:sum(k*abs(x[j]-x[i]) for k,(i,j) in zip(w,edges))
            assert tv(u)==e["tv"] and tv([a+7 for a in u])==tv(u)
            z=[(Q(a)+Q(b))/2 for a,b in zip(u,v)]
            assert tv(z)==Q(e["midpoint_tv"]) and tv(z)<=(tv(u)+tv(v))/2
        case "OFF20-LINE-001":
            a,r,w,x,d,y,lam=p["A"],p["R"],p["w"],p["x"],p["direction"],p["data"],p["lambda"]
            mv=lambda M,u:[sum(Q(ai)*Q(ui) for ai,ui in zip(row,u)) for row in M]
            loss=lambda u:sum(Q(wi)*(ai-yi)**2 for wi,ai,yi in zip(w,mv(a,u),y))+lam*sum(i*i for i in mv(r,u))
            # Independently infer the quadratic coefficients from symmetric samples.
            q0=loss(x);qp=loss([i+j for i,j in zip(x,d)]);qm=loss([i-j for i,j in zip(x,d)])
            curvature=(qp+qm-2*q0)/2;cross=(qp-qm)/4;alpha=-cross/curvature
            assert alpha==Q(e["step"]) and curvature==Q(e["curvature"])
            opt=loss([Q(i)+alpha*j for i,j in zip(x,d)])
            assert opt==Q(e["loss"]) and opt<q0
            for s in [-2,0,1,2]: assert loss([i+Q(s)*j for i,j in zip(x,d)])-opt==curvature*(Q(s)-alpha)**2
        case "OFF20-FV-001" | "OFF20-FV-002":
            c,u,k,dt=list(map(Q,p["capacity"])),list(map(Q,p["values"])),p["conductance"],Q(p["dt"])
            flux=[sum(Q(ki)*(uj-ui) for ki,uj in zip(row,u)) for row,ui in zip(k,u)]
            new=[ui+dt*fi/ci for ui,fi,ci in zip(u,flux,c)]
            assert sum(flux)==0 and sum(ci*ui for ci,ui in zip(c,u))==sum(ci*vi for ci,vi in zip(c,new))
            assert new==list(map(Q,e["update"]))
            if e["stable"]:
                assert all(dt*sum(row)<=ci for row,ci in zip(k,c))
                assert all(min(u)<=v<=max(u) for v in new)
            else: assert min(new)<min(u)
        case "OFF20-PORT-001":
            z,pf,E,H=map(lambda pair:complex(*pair),[p["z"],p["p"],p["E"],p["H"]])
            # Wave decomposition rather than the port transfer formulas.
            a,b=(E+z*H)/2,(E-z*H)/2
            E1,H1=pf*a+b/pf,(pf*a-b/pf)/z
            close(E1,complex(*e["E1"]));close(H1,complex(*e["H1"]))
            close((pf+1/pf)**2/4-(pf-1/pf)**2/4,1)
            close(E1/H1,complex(*e["impedance"]))
        case "OFF20-RAYLEIGH-001" | "OFF20-RAYLEIGH-002":
            k=p["k"]
            # Bisection of the cubic, then evaluate the independent unsquared equation.
            f=lambda x:x**3-8*x*x+(24-16*k)*x-16*(1-k)
            lo,hi=0.0,1.0
            assert f(lo)<0<f(hi)
            for _ in range(60):
                m=(lo+hi)/2
                if f(m)<0:lo=m
                else:hi=m
            root=(lo+hi)/2
            close(root,e["x"],1e-9);close((2-root)**2,4*math.sqrt(1-root)*math.sqrt(1-k*root))
            assert 0<root<1
        case "OFF20-RELAX-001":
            a,b,r,s,t=map(Q,[p["a"],p["b"],p["r"],p["s"],p["t"]])
            # Rates are expressed as multiples of ln 2; integer exponent fixture.
            v=lambda rate:Q(2)**(-int(rate*t))
            y0=a+b;yt=a*v(r)+b*v(s)
            assert y0==Q(e["y0"]) and yt==Q(e["yt"])
            rec=(yt-y0*v(s))/(v(r)-v(s))
            assert rec==a and y0-rec==b
        case "OFF20-BLOCH-001":
            a,b,phase=p["initial"][0],p["initial"][1],p["phase_pi"]*math.pi
            m=complex(a,b)*cmath.exp(1j*phase)
            close(m,complex(*e["rotated"]));close(abs(m)**2,a*a+b*b)
        case "OFF20-THERMAL-001":
            base,a,k,alpha,z,t=(p[k] for k in ("base","amplitude","k","alpha","z","t"))
            w=2*alpha*k*k
            f=lambda z,t:base+a*math.exp(-k*z)*math.cos(w*t-k*z)
            close(f(z,t),e["temperature"])
            h=1e-4
            td=(f(z,t+h)-f(z,t-h))/(2*h)
            zz=(f(z+h,t)-2*f(z,t)+f(z-h,t))/(h*h)
            close(td,alpha*zz,3e-6)
            assert abs(f(z,t)-base)<=abs(a)*math.exp(-k*z)
        case "OFF20-UNITS-001":
            a,b,g,d,u=(Q(p[k]) for k in ("alpha","beta","gamma","delta","u"))
            x=a*u+b
            f=lambda t:((a*t+b)**2-d)/g
            derivative=(f(u+1)-f(u-1))/2
            assert x==Q(e["coordinate"]) and f(u)==Q(e["value"]) and derivative==Q(e["derivative"])
            assert g*derivative/a==2*x
            close(math.log(p["reference"]*p["scale"]/(p["value"]*p["scale"])),math.log(p["reference"]/p["value"]))
        case "OFF20-INDUCTION-001":
            depths=p["depths"];sigma=p["conductivity"]
            responses=(lambda z:1/math.sqrt(1+4*z*z),lambda z:1/(math.sqrt(1+4*z*z)+2*z))
            for r,target in zip(responses,e["apparent"]):
                weights=[r(a)-r(b) for a,b in zip(depths,depths[1:])]+[r(depths[-1])]
                assert all(w>=0 for w in weights);close(sum(weights),1)
                close(sum(w*s for w,s in zip(weights,sigma)),target)
        case "OFF20-CURL-001":
            i,j,k=p["point"];sx,sy,sz=p["scales"]
            f=lambda i,j,k:i*i*j+3*j*k*k+2*i*k
            dx=lambda f:lambda i,j,k:sx*(f(i+1,j,k)-f(i,j,k))
            dy=lambda f:lambda i,j,k:sy*(f(i,j+1,k)-f(i,j,k))
            dz=lambda f:lambda i,j,k:sz*(f(i,j,k+1)-f(i,j,k))
            assert [d(f)(i,j,k) for d in (dx,dy,dz)]==e["gradient"]
            assert dy(dz(f))(i,j,k)==dz(dy(f))(i,j,k)
            assert dx(dy(f))(i,j,k)==dy(dx(f))(i,j,k)
            assert dx(dz(f))(i,j,k)==dz(dx(f))(i,j,k)
        case "OFF20-FEM-001":
            u,v=p["u"],p["v"];edges=p["edges"];lengths=p["lengths"];coef=p["conductivity"]
            M=[[Q(0) for _ in u] for _ in u]
            for (i,j),l,c in zip(edges,lengths,coef):
                w=Q(c,l);M[i][i]+=w;M[j][j]+=w;M[i][j]-=w;M[j][i]-=w
            assembled=sum(Q(ui)*sum(mj*vj for mj,vj in zip(row,v)) for ui,row in zip(u,M))
            assert assembled==Q(e["form"])
            assert all(sum(row)==0 for row in M)
            assert sum(Q(ui)*sum(mj*uj for mj,uj in zip(row,u)) for ui,row in zip(u,M))==Q(e["energy"])
        case "OFF20-EVIDENCE-001":
            q=list(map(Q,p["model_prior"]));pr=[list(map(Q,row)) for row in p["conditional_prior"]];l=p["likelihood"]
            weights=[[a*b*Q(c) for b,c in zip(row,lr)] for a,row,lr in zip(q,pr,l)]
            total=sum(map(sum,weights));post=[[a/total for a in row] for row in weights]
            assert total==Q(e["evidence"]) and sum(map(sum,post))==1
            assert list(map(sum,post))==list(map(Q,e["model_weight"]))
        case "OFF20-ELASTIC-001":
            rho,K,G=p["rho"],p["bulk"],p["shear"]
            vs2=Q(G,rho);vp2=(Q(K)+Q(4*G,3))/rho
            assert vs2==Q(e["vs2"]) and vp2==Q(e["vp2"])
            assert rho*(vp2-Q(4,3)*vs2)==K
            v=math.sqrt(float(vp2));z,t=p["z"],p["t"]
            f=lambda z,t:math.sin(z-v*t)
            h=1e-4;tt=(f(z,t+h)-2*f(z,t)+f(z,t-h))/h**2;zz=(f(z+h,t)-2*f(z,t)+f(z-h,t))/h**2
            close(rho*tt,float(K+Q(4*G,3))*zz,5e-6)
        case "OFF20-CORR-001":
            x,template=p["x"],p["template"]
            get=lambda j:template[j] if 0<=j<len(template) else 0
            out=[sum(v*get(i-lag) for i,v in enumerate(x)) for lag in p["lags"]]
            assert out==e["correlation"]
        case "OFF20-PHOTON-001":
            P=[[Q(c) for c in row] for row in p["response"]];x=p["source"]
            counts=[sum(a*b for a,b in zip(row,x)) for row in P]
            assert counts==list(map(Q,e["counts"])) and sum(x)-sum(counts)==Q(e["lost"])
            assert all(sum(col)<=1 for col in zip(*P))
            assert all(row[-1]==0 for row in P)
        case "OFF20-GEODETIC-001":
            a,b,s,d,v=(p[k] for k in ("a","b","shift","direction","null"))
            base=[y-x for x,y in zip(a,b)]
            assert base==e["baseline"] and [y+z-(x+z) for x,y,z in zip(a,b,s)]==base
            assert sum(x*y for x,y in zip(d,v))==0
            assert sum(x*y for x,y in zip(d,base))==e["los"]
        case _:
            raise ValueError(f"unknown batch 020 fixture {case['id']}")
