"""Independent exact/numeric fixtures for offline L2 batch 018.

These evaluate mathematical examples, not the Lean definitions or proof terms.
They cannot serve as kernel or native implementation evidence.
"""
from fractions import Fraction as F
import math


def vector(x):
    return list(map(F, x))


def matvec(A, x):
    return [sum(a*b for a,b in zip(row,x)) for row in A]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def verify(case):
    p=case['parameters']; e=case['expected']
    match case['id']:
        case 'OFF18-DIM-001':
            d=vector(p['dim']); q=F(p['power']); u=vector(p['input_dim'])
            assert [q*x for x in d]==vector(e['powered'])
            assert [x-y for x,y in zip(d,u)]==vector(e['derivative_dim'])
            assert [2*q*x for x in d]==d
        case 'OFF18-FRAME-001':
            A=list(map(vector,p['A'])); x=vector(p['x']); b=vector(p['offset'])
            y=matvec(A,x); assert y==vector(e['rotated'])
            z=[a+c for a,c in zip(y,b)]; assert z==vector(e['translated'])
            AT=list(zip(*A)); assert matvec(AT,y)==x
            assert dot(y,y)==dot(x,x)
            assert all(dot(col,col)==1 for col in AT) and dot(*AT)==0
        case 'OFF18-CLOCK-001':
            g,b,h,c,j,d,t,delta=map(F,[p[k] for k in ('g','b','h','c','j','d','t','delta')])
            first=g*t+b; second=h*((first-b)/g)+c; third=j*((second-c)/h)+d
            assert [first,second,third]==vector(e['timestamps'])
            assert g*(t+delta)+(b-g*delta)==first and j*((first-b)/g)+d==third
        case 'OFF18-ROBUST-001':
            lo,hi,threshold=map(F,[p['lo'],p['hi'],p['threshold']]); xs=vector(p['x']); rs=vector(p['r'])
            dist=lambda x: max(0,lo-x,x-hi)
            assert [dist(x) for x in xs]==vector(e['distance'])
            assert all(abs(dist(a)-dist(b))<=abs(a-b) for a in xs for b in xs)
            huber=lambda r: r*r/2 if abs(r)<=threshold else threshold*(abs(r)-threshold/2)
            assert [huber(r) for r in rs]==vector(e['huber'])
            assert all(0<=huber(r)<=r*r/2 and huber(-r)==huber(r) for r in rs)
        case 'OFF18-VAR-001':
            A=list(map(vector,p['A'])); w=vector(p['w']); y=vector(p['y']); x=vector(p['x']); u=vector(p['u']); lam=F(p['lambda'])
            d=[b-a for a,b in zip(x,u)]; r=[a-b for a,b in zip(matvec(A,x),y)]; Ad=matvec(A,d)
            loss=lambda v: sum(wi*(ai-yi)**2 for wi,ai,yi in zip(w,matvec(A,v),y))+lam*dot(v,v)
            cross=sum(wi*ri*di for wi,ri,di in zip(w,r,Ad))+lam*dot(x,d)
            curvature=sum(wi*di*di for wi,di in zip(w,Ad))+lam*dot(d,d)
            assert [loss(x),loss(u),cross,curvature]==vector(e['values'])
            assert loss(u)-loss(x)==2*cross+curvature
            t=-cross/curvature
            assert t==F(e['line_step']) and loss([a+t*b for a,b in zip(x,d)])==F(e['line_loss'])
        case 'OFF18-MIX-001':
            P=list(map(vector,p['P'])); c=vector(p['capacity']); u=vector(p['initial'])
            assert all(sum(row)==1 and min(row)>=0 for row in P)
            assert matvec(list(zip(*P)),c)==c
            v=matvec(P,u); w=matvec(P,v)
            assert v==vector(e['first']) and w==vector(e['second'])
            assert dot(c,u)==dot(c,v)==dot(c,w)==F(e['mass'])
            assert all(min(u)<=x<=max(u) for x in v+w)
        case 'OFF18-DC-001':
            bottom=F(p['bottom']); layers=[vector(x) for x in p['layers']]
            f=lambda r,z,t:r*(z+r*t)/(r+z*t)
            z=bottom
            for r,t in reversed(layers):
                assert r>0 and z>0 and 0<=t<=1
                new=f(r,z,t); assert min(r,z)<=new<=max(r,z)
                assert f(r,z,0)==z and f(r,z,1)==r and f(r,r,t)==r
                z=new
            assert z==F(e['surface'])
        case 'OFF18-IP-001':
            w=vector(p['w']); tau=vector(p['tau']); omega=F(p['omega'])
            re=sum(a/(1+(omega*t)**2) for a,t in zip(w,tau)); im=sum(-a*omega*t/(1+(omega*t)**2) for a,t in zip(w,tau))
            assert [re,im,sum(w)]==vector(e['response'])
            assert 0<=re<=sum(w) and im<=0
        case 'OFF18-ELASTIC-001':
            K,G=F(p['K']),F(p['G']); strain=vector(p['strain']); tr=sum(strain[:3]); dev=[v-tr/3 for v in strain[:3]]+strain[3:]
            contract=lambda a,b:dot(a[:3],b[:3])+2*dot(a[3:],b[3:])
            stress=[K*tr+2*G*v for v in dev[:3]]+[2*G*v for v in dev[3:]]
            energy=K*tr*tr/2+G*contract(dev,dev)
            assert stress==vector(e['stress']) and energy==F(e['energy'])
            assert sum(dev[:3])==0 and contract(stress,strain)==2*energy
        case 'OFF18-MAG-001':
            chi,N,H=map(F,[p['chi'],p['N'],p['H']]); M=chi*H/(1+chi*N); inside=H-N*M
            assert [M,inside]==vector(e['M_Hinternal'])
            assert M==chi*inside and M<=chi*H and M/inside==chi
        case 'OFF18-RAY-001':
            ps=vector(p['p']); hs=vector(p['h']); ss=vector(p['s']); cs=vector(p['c']); q,offset=F(p['q']),F(p['offset'])
            assert all(s*s+c*c==1 and p*s==q and c>0 for p,s,c in zip(ps,ss,cs))
            offsets=[h*s/c for h,s,c in zip(hs,ss,cs)]; assert offsets==vector(e['offsets']) and sum(offsets)<=offset
            actual=sum(float(p)*math.hypot(float(h),float(a)) for p,h,a in zip(ps,hs,offsets))+float(q*(offset-sum(offsets)))
            critical=q*offset+sum(p*h*c for p,h,c in zip(ps,hs,cs)); assert critical==F(e['time']) and math.isclose(actual,float(critical))
            assert sum(p*h for p,h in zip(ps,hs))+q*offset==F(e['vertical_competitor'])>=critical
        case 'OFF18-SPECTRUM-001':
            R=list(map(vector,p['R'])); a=vector(p['activity']); b=vector(p['background']); t=F(p['exposure'])
            E=[t*(x+y) for x,y in zip(matvec(R,a),b)]; assert E==vector(e['expected_counts'])
            eff=[sum(col) for col in zip(*R)]; assert eff==vector(e['efficiency'])
            assert sum(E)==t*(dot(eff,a)+sum(b))
            assert matvec([[2*v for v in row] for row in R],[v/2 for v in a])==matvec(R,a)
        case 'OFF18-IIR-001':
            a,b,u=F(p['a']),F(p['b']),F(p['u']); x,y=vector(p['initial'])
            history=[]
            for i in range(1,p['n']+1):
                x=a*x+b*u; y=a*y+b*u; history.append(x)
                assert abs(x-y)==abs(a)**i*abs(F(p['initial'][0])-F(p['initial'][1]))
            assert history==vector(e['history']) and y==F(e['other_final'])
        case 'OFF18-SPATIAL-001':
            phi=list(map(vector,p['phi'])); target=vector(p['target']); w=vector(p['w']); v=vector(p['variance']); noise=vector(p['noise']); y=vector(p['y'])
            residual=[a-b for a,b in zip(matvec(list(zip(*phi)),w),target)]
            variance=dot(v,[x*x for x in residual])+dot(noise,[x*x for x in w])
            assert dot(w,y)==F(e['prediction']) and variance==F(e['variance'])
            prior,cov,obs=vector(p['scalar']); assert cov*cov<=prior*obs
            cond=prior-cov*cov/obs; assert cond==F(e['conditional_variance'])
            opt=cov/obs; assert prior-2*opt*cov+opt*opt*obs==cond
        case 'OFF18-JOINT-001':
            A=list(map(vector,p['A'])); B=list(map(vector,p['B'])); x=vector(p['x']); y=vector(p['alternative']); d=[a-b for a,b in zip(x,y)]
            assert x!=y and matvec(A,x)==matvec(A,y)==vector(e['obs_a']) and matvec(B,x)==matvec(B,y)==vector(e['obs_b'])
            assert all(z==0 for z in matvec(A,d)+matvec(B,d)) and d==vector(e['null'])
        case 'OFF18-DIRICHLET-001':
            k1,k2=vector(p['weights']); left,right=vector(p['boundary']); mid=(k1*left+k2*right)/(k1+k2)
            assert mid==F(e['interior'])
            flux=[k1*(mid-left),k2*(right-mid)]; L=[-flux[0],flux[0]-flux[1],flux[1]]
            assert L==vector(e['laplacian']) and sum(L)==0
            assert dot([left,mid,right],L)==F(e['energy'])
        case 'OFF18-ANISO-001':
            A=list(map(vector,p['A'])); u=vector(p['gradient']); k=vector(p['conductivity']); au=matvec(A,u)
            flux=matvec(list(zip(*A)),[a*b for a,b in zip(k,au)])
            assert flux==vector(e['response']) and dot(u,flux)==F(e['energy'])
            assert dot(u,flux)==dot(k,[x*x for x in au])>0
        case 'OFF18-FILTER-001':
            P=list(map(vector,p['transition'])); prob=vector(p['prior']); likelihood=vector(p['likelihood'])
            prediction=matvec(list(zip(*P)),prob); assert prediction==vector(e['prediction']) and sum(prediction)==1
            product=[x*y for x,y in zip(prediction,likelihood)]; evidence=sum(product)
            assert evidence==F(e['evidence']) and [v/evidence for v in product]==vector(e['posterior'])
        case 'OFF18-PATH-001':
            l=vector(p['length']); rho=vector(p['density']); alt=vector(p['alternative']); k=F(p['coefficient'])
            mass=dot(l,rho); assert mass==dot(l,alt)==F(e['mass']) and rho!=alt
            transmission=math.exp(-float(k*mass)); assert math.isclose(transmission,e['transmission'],rel_tol=1e-12)
            assert math.isclose(-math.log(transmission)/float(k),float(mass))
        case _:
            raise ValueError(f'unknown offline L2 case {case["id"]}')
