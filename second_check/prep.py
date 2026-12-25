# constants from Arb (python-flint) + exact rational checks of the control net / free surface
import numpy as np,sys
from flint import arb,ctx
from fractions import Fraction as F
ctx.prec=160
d=np.load(sys.argv[1]);sk,tk,c1,c2,h=d['sk'],d['tk'],d['c1'],d['c2'],float(d['h']);sub=int(sys.argv[2])
ns,nt=len(sk)-1,len(tk)-1;i0=int(np.where(sk==0)[0][0])
S=lambda x:x.mid().str(30,radius=False)
def chk(x): assert float(x.rad())<1e-35*max(1e-30,abs(float(x.mid()))) or float(x.rad())<1e-35; return S(x)
hp=arb.pi()/2
with open('data.txt','w') as f:
    print(ns,nt,i0,sub,chk(hp),float(h).hex(),file=f)
    print(*[float(v).hex() for v in sk],file=f);print(*[float(v).hex() for v in tk],file=f)
    for c in (c1,c2):
        for r in c: print(*[float(v).hex() for v in r],file=f)
    # cell centres: sub-cell (j+1/2)/sub in each element
    from flint import fmpq
    q=lambda v:arb(F(v).numerator)/arb(F(v).denominator)
    for e in range(ns):
        for j in range(sub):
            sc=F(sk[e])+(F(sk[e+1])-F(sk[e]))*F(2*j+1,2*sub);a=q(sc);print(chk((-a).exp()),chk((2*a).exp()),chk((-2*a).exp()),file=f)
    print(chk((2*q(sk[0])).exp()),chk((2*q(sk[-1])).exp()),file=f)
    for k in range(nt):
        for j in range(sub):
            tc=F(tk[k])+(F(tk[k+1])-F(tk[k]))*F(2*j+1,2*sub);a=q(tc)*hp;print(chk(a.sin()),chk(a.cos()),chk(a),file=f)
# --- exact structure
assert (c1[:,0]==0).all() and (c1[0]==c1[1]).all() and (c1[-2:]==0).all() and (c2[-2:]==0).all() and (c1[:2*i0+2,-1]==-1).all() and tk[0]==0 and tk[-1]==1
assert (np.diff(sk)>0).all() and (np.diff(tk)>0).all()
# d psi1/dR = 1+U+U_s on Theta=pi/2, exactly, by Bernstein subdivision in rationals
C=[F(v) for v in c1[:,-1]];sf=[F(v) for v in sk];H=[sf[i+1]-sf[i] for i in range(ns)]
J=[C[0]]+[(C[2*i]*H[i]+C[2*i+1]*H[i-1])/(H[i-1]+H[i]) for i in range(1,ns)]+[C[2*ns+1]]
def mini(b,dep=0):
    if min(b)>0: return min(b)
    assert dep<12 and b[0]>0 and b[-1]>0,'not positive'
    l=[b[0]];r=[b[-1]];c=b
    while len(c)>1: c=[(x+y)/2 for x,y in zip(c,c[1:])];l.append(c[0]);r.append(c[-1])
    return min(mini(l,dep+1),mini(r[::-1],dep+1))
m=[]
for e in range(ns):
    P=[J[e],C[2*e+1],C[2*e+2],J[e+1]]
    if e<i0: assert P==[-1]*4; continue
    D=[3*(P[i+1]-P[i])/H[e] for i in range(3)];D3=[D[0],(D[0]+2*D[1])/3,(2*D[1]+D[2])/3,D[2]]
    b=[1+p+q_ for p,q_ in zip(P,D3)]
    if e==i0: assert P[0]==P[1]==-1 and P[2]>-1 and P[3]>P[2]; print('first free element: 1+U Bezier',[float(1+p) for p in P]);
    else: m.append(float(mini(b)))
print('exact: min dpsi1/dR beyond first free element >=',min(m))
