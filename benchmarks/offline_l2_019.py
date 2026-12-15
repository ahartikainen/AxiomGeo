"""Independent fixtures for offline L2 batch 019.

These check selected analytic/numerical examples, not the Lean terms.
The offline candidate campaign remains unverified until the real audit.
"""
from fractions import Fraction as F
import math
import cmath


def V(x):
    return list(map(F, x))


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def mv(A,x):
    return [dot(row,x) for row in A]


def near(a,b, rel=1e-10, abs_=1e-10):
    assert math.isclose(a,b,rel_tol=rel,abs_tol=abs_), (a,b)


def verify(case):
    p,e=case['parameters'],case['expected']
    match case['id']:
        case 'OFF19-FLUX-001':
            a,b,u,v,x=map(F,[p[k] for k in ('a','b','ua','ub','x')])
            R=lambda t:t+t**3/3
            k=lambda t:1/(1+t*t)
            q=(v-u)/(R(b)-R(a))
            potential=lambda t:u+q*(R(t)-R(a))
            assert q==F(e['flux']) and potential(x)==F(e['value'])
            assert potential(a)==u and potential(b)==v
            # Exact symmetric difference for a cubic after removing its known h^2 term.
            for t in (a,x,b):
                d=F(1,1000)
                derivative=(potential(t+d)-potential(t-d))/(2*d)-q*d*d/3
                assert k(t)*derivative==q
        case 'OFF19-FIELD-001':
            a,b,c,d,f,g,h,i,j,k=V(p['coef']); x,y,z=V(p['xyz'])
            def U(x,y,z):
                return a*x*x+b*y*y+c*z*z+d*x*y+f*y*z+g*z*x+h*x+i*y+j*z+k
            s=F(1,100)
            xyz=[x,y,z]; deriv=[]; second=[]
            for n in range(3):
                plus=xyz[:];minus=xyz[:];plus[n]+=s;minus[n]-=s
                deriv.append((U(*plus)-U(*minus))/(2*s))
                second.append((U(*plus)-2*U(*xyz)+U(*minus))/(s*s))
            assert deriv==V(e['gradient']) and sum(second)==F(e['laplacian'])
            assert (U(x+s,y+s,z)-U(x-s,y+s,z)-U(x+s,y-s,z)+U(x-s,y-s,z))/(4*s*s)==F(e['mixed_xy'])
        case 'OFF19-FEM-001':
            a,b,k,u,v,r,s,x=map(F,[p[n] for n in ('a','b','k','u','v','p','q','x')])
            N1=lambda t:(b-t)/(b-a); N2=lambda t:(t-a)/(b-a)
            U=lambda t:u*N1(t)+v*N2(t); W=lambda t:r*N1(t)+s*N2(t)
            assert U(a)==u and U(b)==v and U(x)==F(e['value']) and N1(x)+N2(x)==1
            # Independent constant-gradient stiffness via two exact subintervals.
            mid=(a+b)/2
            stiffness=0;energy=0
            for l,h in ((a,mid),(mid,b)):
                du=(U(h)-U(l))/(h-l);dw=(W(h)-W(l))/(h-l)
                stiffness+=k*du*dw*(h-l);energy+=k*du*du*(h-l)
            assert stiffness==F(e['stiffness']) and energy==F(e['energy'])
        case 'OFF19-RES-001':
            A=list(map(V,p['A']));sol,x=V(p['solution']),V(p['candidate']);alpha=F(p['alpha'])
            b=mv(A,sol); r=[a-b for a,b in zip(mv(A,x),b)]; d=[a-b for a,b in zip(x,sol)]
            assert r==V(e['residual']) and dot(d,d)==F(e['error_sq']) and dot(r,r)==F(e['residual_sq'])
            assert A[0][1]==A[1][0]
            assert all(A[i][i]-sum(abs(v) for j,v in enumerate(row) if j!=i)>=alpha for i,row in enumerate(A))
            assert alpha**2*dot(d,d)<=dot(r,r) and dot(d,r)**2<=dot(d,d)*dot(r,r)
        case 'OFF19-REG-001':
            A,R=list(map(V,p['A'])),list(map(V,p['R']));w,v=V(p['w']),V(p['v']);y,z=V(p['y']),V(p['z'])
            x,u=V(p['x']),V(p['u']);d=[a-b for a,b in zip(u,x)]
            loss=lambda m:sum(k*(a-b)**2 for k,a,b in zip(w,mv(A,m),y))+sum(k*(a-b)**2 for k,a,b in zip(v,mv(R,m),z))
            energy=sum(k*a*a for k,a in zip(w,mv(A,d)))+sum(k*a*a for k,a in zip(v,mv(R,d)))
            assert loss(x)==0 and loss(u)==energy==F(e['gap'])
            assert mv(A,V([1,-1]))==[0] and mv(R,V([1,-1]))!=[0]
        case 'OFF19-NONLINEAR-001':
            w,c,r,m,d=map(V,[p[n] for n in ('w','current','actual','model','remainder')])
            loss=lambda x:sum(k*t*t for k,t in zip(w,x))
            bound=sum(k*(2*abs(t)*s+s*s) for k,t,s in zip(w,m,d))
            assert all(abs(a-b)<=s for a,b,s in zip(r,m,d))
            assert loss(c)==F(e['current']) and loss(r)==F(e['actual']) and loss(m)==F(e['model']) and bound==F(e['bound'])
            assert abs(loss(r)-loss(m))<=bound<loss(c)-loss(m) and loss(r)<loss(c)
        case 'OFF19-INTERVAL-001' | 'OFF19-INTERVAL-002':
            c,r,x,a,b,y=map(F,[p[k] for k in ('centre','radius','x','num_centre','num_radius','numerator')])
            margin=abs(c)-r
            assert abs(x-c)<=r and abs(y-a)<=b and margin>0
            rc=1/c;rr=r/(abs(c)*margin)
            dc=a*rc;dr=abs(a)*rr+abs(rc)*b+b*rr
            assert rc==F(e['reciprocal_centre']) and rr==F(e['reciprocal_radius'])
            assert dc==F(e['division_centre']) and dr==F(e['division_radius'])
            assert abs(1/x-rc)<=rr and abs(y/x-dc)<=dr
        case 'OFF19-MOMENT-001':
            w=V(p['w']);P=list(map(V,p['P']));X=list(map(V,p['X']))
            assert sum(w)==1 and all(sum(row)==1 for row in P)
            means=[dot(a,b) for a,b in zip(P,X)]
            mean=dot(w,means);within=sum(wi*sum(pi*(xi-mi)**2 for pi,xi in zip(pr,xr)) for wi,pr,xr,mi in zip(w,P,X,means))
            between=sum(wi*(mi-mean)**2 for wi,mi in zip(w,means))
            joint=sum(wi*pi*(xi-mean)**2 for wi,pr,xr in zip(w,P,X) for pi,xi in zip(pr,xr))
            assert means==V(e['conditional_mean']) and mean==F(e['mean'])
            assert within==F(e['within']) and between==F(e['between']) and joint==F(e['total'])==within+between
        case 'OFF19-COMPLEX-001':
            b,x,y,c,s=map(float,[p[k] for k in ('b','x','y','c','s')]);u,v=c*x-s*y,s*x+c*y
            near(u,e['rotated'][0]);near(v,e['rotated'][1]);near(u*u+v*v,e['energy'])
            density=lambda x:math.sqrt(b/math.pi)*math.exp(-b*x*x)
            near(density(x)*density(y),density(u)*density(v))
            h=0.005;n=3200
            # Midpoint quadrature is independent of the closed-form integral theorem.
            mass=sum(density(-8+(i+0.5)*h)*h for i in range(n))
            near(mass*mass,1,rel=1e-9)
        case 'OFF19-REFLECT-001':
            z1,z2=V(p['impedances']);load=F(p['load']);r=(z2-z1)/(z2+z1)
            assert r==F(e['interface']) and abs(r)<1
            assert (z1-z2)/(z1+z2)==-r
            for ri,t in reversed(p['layers']):
                ri,t=F(ri),F(t);s=t*load
                assert abs(ri)<1 and abs(s)<1 and 1+ri*s>0
                load=(ri+s)/(1+ri*s);assert abs(load)<1
            assert load==F(e['stack'])
        case 'OFF19-DISP-001' | 'OFF19-DISP-002':
            A,B,z=map(float,[p[k] for k in ('A','B','z')]);wave=cmath.sqrt(complex(A,B))
            near(wave.real,e['phase']);near(wave.imag,e['attenuation']);near(abs(wave*wave-complex(A,B)),0)
            assert wave.imag>=0 and abs(cmath.exp(1j*wave*z))<=1+1e-12
        case 'OFF19-DARCY-001':
            T,Q,r0,h0,r=p['T'],p['Q_over_pi']*math.pi,p['r0'],p['h0'],math.exp(p['log_r'])
            U=lambda x:h0+Q/(2*math.pi*T)*math.log(x/r0)
            near(U(r0),h0);near(U(r),e['head']);near(Q*math.log(r/r0)/(2*math.pi*(U(r)-U(r0))),T)
            dx=1e-5;derivative=(U(r+dx)-U(r-dx))/(2*dx)
            near(2*math.pi*T*r*derivative,Q,rel=1e-8)
            near(h0+3*Q/(2*math.pi*3*T)*math.log(r/r0),U(r))
        case 'OFF19-DECAY-001':
            p0,d0,l,t=p['parent'],p['daughter'],p['rate_ln2']*math.log(2),p['time']
            D=lambda x:(d0+l*p0*x)*math.exp(-l*x)
            P=lambda x:p0*math.exp(-l*x)
            near(D(0),d0);near(D(t),e['daughter']);near(P(t),e['parent']);assert D(t)>=0
            h=1e-5
            near((D(t+h)-D(t-h))/(2*h),l*(P(t)-D(t)),rel=1e-8)
            near((D(t+h)+P(t+h)-D(t-h)-P(t-h))/(2*h),-l*D(t),rel=1e-8)
        case 'OFF19-SPECTRAL-001':
            h,y,l,x=map(F,[p[k] for k in ('h','y','lambda','trial')]);z=h*y/(h*h+l)
            loss=lambda t:(h*t-y)**2+l*t*t
            assert z==F(e['recovered']) and loss(z)==F(e['loss']) and loss(x)-loss(z)==F(e['gap'])
            assert (h*h+l)*(x-z)**2==loss(x)-loss(z) and 4*l*(h/(h*h+l))**2<=1
        case 'OFF19-TEMPLATE-001':
            t,y=V(p['template']),V(p['data']);a=dot(y,t)/dot(t,t);r=[yi-a*ti for yi,ti in zip(y,t)]
            assert a==F(e['amplitude']) and r==V(e['residual']) and dot(r,r)==F(e['error']) and dot(r,t)==0
            assert dot(y,t)**2<=dot(y,y)*dot(t,t)
        case 'OFF19-DERIV-001':
            A=list(map(V,p['A']));w,y=V(p['w']),V(p['y']);t=F(p['t'])
            f=lambda x:[x*x,3*x+1];d=[2*t,3];pred=mv(A,f(t));r=[2*wi*(pi-yi) for wi,pi,yi in zip(w,pred,y)]
            adj=mv(list(zip(*A)),r);direction=dot(adj,d)
            assert pred==V(e['predicted']) and adj==V(e['adjoint']) and direction==F(e['derivative'])==dot(r,mv(A,d))
            loss=lambda x:sum(wi*(pi-yi)**2 for wi,pi,yi in zip(w,mv(A,f(x)),y))
            h=F(1,10000);numeric=(loss(t+h)-loss(t-h))/(2*h)
            near(float(numeric),float(direction),rel=1e-6)
        case 'OFF19-BORE-001':
            a,b=V(p['a']),V(p['b']);s,t=F(p['s']),F(p['t']);point=lambda r:[x+r*(y-x) for x,y in zip(a,b)]
            v,u=point(s),point(t);d=[x-y for x,y in zip(v,u)];base=[y-x for x,y in zip(a,b)]
            assert v==V(e['point_s']) and u==V(e['point_t']) and dot(d,d)==F(e['dist_sq'])==(s-t)**2*dot(base,base)
            assert [y+(1-s)*(x-y) for x,y in zip(a,b)]==v
        case 'OFF19-DIPOLE-001':
            n,m,s=V(p['axis']),V(p['moment']),V(p['receiver']);k,r=F(p['k']),F(p['r'])
            # Independently build the finite dipole tensor and multiply vectors.
            D=[[k/r**3*(3*x*y-(1 if i==j else 0)) for j,y in enumerate(n)] for i,x in enumerate(n)]
            field=mv(D,m);value=dot(s,field)
            assert field==V(e['field']) and value==F(e['coupling'])==dot(m,mv(D,s))
            assert value==k/r**3*(3*dot(m,n)*dot(s,n)-dot(s,m))
        case _:
            raise ValueError(f"unknown fixture {case['id']}")
