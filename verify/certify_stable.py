"""Rigorous upper bound of the constant S (Theorem 14 of the paper).  S <= 1 implies lambda_c <= (1-c)^(1/4).
Midpoint-radius arithmetic in numpy; every operation enlarges the radius by EPS*(size), which covers
rounding of + - * / sqrt exp log sin cos atan2 (assumed accurate to a few ulp)."""
import numpy as np, time
from math import comb
from fractions import Fraction as Fr
EPS=1e-14
E,Y,T1=.29,.4,.68
BS=[.05,.15,.3,.6,1.2,2.5,5.]; BE=[40,55,70,85]
WT=[[57,53,5],[22,86,55],[11,67,55],[10,46,63],[0,30,67],[0,0,58],[0,0,50],[0,0,36],[0,0,67],[0,0,91],[0,0,71]]
assert sum(map(sum,WT))==1000
M=14
# --- exact check of the algebra: admissible (s,alpha,beta,c)
s_,al,be_,c_=Fr(22396,10000),Fr(3232,10000),Fr(1),Fr(2013,10000); e_,y_=Fr(29,100),Fr(4,10)
X_=s_-c_*(1+1/be_); Y_=4-s_-c_*(1+1/al+be_)
assert X_>0 and Y_>=y_*X_ and c_*(1+al)<=e_/2*X_
assert Fr(9454,10000)**4>=1-c_
class B:
    __slots__=('m','r')
    def __init__(s,m,r=0.): s.m=np.asarray(m); s.r=np.asarray(r,float)
    def __add__(s,o):
        o=bb(o); m=s.m+o.m; return B(m,(s.r+o.r+EPS*(abs(s.m)+abs(o.m)))*(1+EPS))
    __radd__=__add__
    def __neg__(s): return B(-s.m,s.r)
    def __sub__(s,o): return s+(-bb(o))
    def __rsub__(s,o): return bb(o)+(-s)
    def __mul__(s,o):
        o=bb(o); a,b=abs(s.m),abs(o.m); return B(s.m*o.m,(a*o.r+b*s.r+s.r*o.r+EPS*a*b)*(1+4*EPS))
    __rmul__=__mul__
    def inv(s):
        a=abs(s.m)*(1-EPS); lo=a-s.r; bad=~(lo>0)
        lo=np.where(bad,1.,lo); m=1/np.where(bad,1.,s.m)
        return B(m,np.where(bad,1e60,(s.r/(lo*np.where(bad,1,a))+EPS/lo)*(1+4*EPS)))
    def hi(s): return (abs(s.m)+s.r)*(1+4*EPS)
    @property
    def real(s): return B(s.m.real,s.r)
def bb(x): return x if isinstance(x,B) else B(x)
def iv(lo,hi):   # real ball from an interval
    m=(lo+hi)/2; return B(m,((hi-lo)/2+EPS*(abs(lo)+abs(hi)))*(1+4*EPS))
def up(x): return x*(1+8*EPS)
def dn(x): return x*(1-8*EPS)
T0=2/(2-E)-T1                      # t0+t1=2/(2-e)
Tz=T0
# |c_m| <= 2 K_0/t1^m, so the tail costs 2 K_0^2 sum_{m>M} N_m/t1^{2m}, N_m <= 2pi T0^{2m+1}/(2m+1)
q=(T0/T1)**2; TAIL=up(2*2*np.pi*T0*q**(M+1)/(2*M+3)/(1-q))
def moment(m):
    e=Fr(29,100); t0=2/(2-e)-Fr(68,100); return float(t0**(2*m+1)/(2*m+1)-(2-e)*t0**(2*m+2)/(2*m+2))*2*np.pi*(1+1e-13)
NM=[moment(m) for m in range(M+1)]
def bern(u0,u1,w):   # interval of the density g on u in [u0,u1], zero outside (0,1)
    inside=(u0>=0)&(u1<=1); off=(u1<0)|(u0>1); a=np.clip(u0,0,1);b=np.clip(u1,0,1)
    pmax=np.where((a<=.5)&(b>=.5),.25,np.maximum(a*(1-a),b*(1-b))); pmin=np.minimum(a*(1-a),b*(1-b))
    hi=3*(w[0]*(1-a)**2+2*w[1]*pmax+w[2]*b**2); lo=3*(w[0]*(1-b)**2+2*w[1]*pmin+w[2]*a**2)
    lo=np.where(inside,lo,0); hi=np.where(off,0,hi)
    return iv(lo,hi)*(1/(1-T1))
def cells(r0,r1,p0,p1,axis):
    """zeta=1-r e^{-i p}, i.e. angle p measured from the NEGATIVE axis, p in (0,pi); cell [r0,r1]x[p0,p1].
    returns upper bound of 2*int S-density over the cell (factor 2: complex conjugate half)."""
    n=len(r0); rc=(r0+r1)/2; pc=(p0+p1)/2; dr=(r1-r0)/2; dp=(p1-p0)/2
    e=np.exp(-1j*pc); z=B(1-rc*e,up(dr+r1*dp)+EPS*(1+r1))
    tlo=np.maximum(dn(abs(z.m))-z.r,T1); thi=up(abs(z.m))+z.r
    dead=thi<T1
    r1_=dn(2-1/tlo-E); r2_=dn(2*Y/(1+Y)-E); rho=np.where(thi<1.4*(1-1e-12),r1_,np.where(tlo>1.4*(1+1e-12),r2_,np.minimum(r1_,r2_)))
    assert (rho>0).all()
    # y range
    s0=np.minimum(np.sin(p0),np.sin(p1))-EPS; s1=np.where((p0<=np.pi/2)&(p1>=np.pi/2),1,np.maximum(np.sin(p0),np.sin(p1)))+EPS
    ylo=np.maximum(dn(r0*np.maximum(s0,0)),0); yhi=up(r1*s1)
    c0=np.minimum(np.cos(p0),np.cos(p1))-EPS;c1=np.maximum(np.cos(p0),np.cos(p1))+EPS
    prods=np.array([r0*c0,r0*c1,r1*c0,r1*c1]); xlo=1-prods.max(0)-EPS*(1+r1); xhi=1-prods.min(0)+EPS*(1+r1)
    amin=np.pi/(2*np.pi-2*BE[0]*np.pi/180); ex=1-amin
    # everything is divided by F=y^{-ex} if axis else F=1
    if axis: fac=iv(np.zeros(n)+ylo**ex*(1-1e-13),yhi**ex*(1+1e-13))
    tot=[B(np.zeros(n,complex),np.zeros(n)) for _ in range(M+1)]
    zi=z.inv(); zp=[bb(np.ones(n))]
    for m in range(M): zp.append(zp[-1]*zi)
    for b,w in zip(BS,WT):
        zb=z+b; ra=abs(zb.m); lo=dn(ra)-zb.r; hi=up(ra)+zb.r
        u0=(lo-b-T1)/(1-T1)-1e-12*(1+b); u1=(hi-b-T1)/(1-T1)+1e-12*(1+b)
        I=np.nonzero((u1>0)&(u0<1)&~dead)[0]
        if not len(I): continue
        w=np.array(w)/1000; lo_=np.maximum(lo[I],b+T1); hi_=np.maximum(hi[I],lo_)
        sc=bern(u0[I],u1[I],w)*iv(lo_,hi_).inv()*(1/(2*np.pi))
        if axis: sc=sc*B(fac.m[I],fac.r[I])
        zz=B(zi.m[I],zi.r[I]); zbI=B(zb.m[I],zb.r[I])
        lead=zz*zbI*2*sc
        put(tot,0,I,(zz*(2*b)+1.)*sc)
        for m in range(1,M+1): put(tot,m,I,lead*B(zp[m].m[I],zp[m].r[I]))
    for bd,w in zip(BE,WT[len(BS):]):
        be=bd*np.pi/180; a=np.pi/(2*np.pi-2*be); cot=np.cos(be)/np.sin(be); sb=np.sin(be)
        vlo=xlo-yhi*cot; vhi=xhi-ylo*cot
        # sharper: v linear in zeta, range centre +- radius/sin(beta)
        vc=z.m.real-z.m.imag*cot; vr=z.r/sb; vlo=np.maximum(vlo,vc-vr)-1e-12*(1+r1); vhi=np.minimum(vhi,vc+vr)+1e-12*(1+r1)
        u0=(vlo-T1)/(1-T1);u1=(vhi-T1)/(1-T1)
        I=np.nonzero((u1>0)&(u0<1)&~dead)[0]
        if not len(I): continue
        g=bern(u0[I],u1[I],np.array(w)/1000)
        a0=np.clip(vlo[I],T1,1);a1=np.clip(vhi[I],T1,1); l0=ylo[I]/sb*(1-1e-13); l1=yhi[I]/sb*(1+1e-13)
        # power series of (v-w)^a in w
        W=[]; co=1.
        for m in range(M+1):
            if m: co=co*(m-1-a)/m
            p=a-m; x0=a0**p;x1=a1**p; W.append(iv(np.minimum(x0,x1)*(1-1e-13),np.maximum(x0,x1)*(1+1e-13))*co)
        La=iv(l0**a*(1-1e-13),l1**a*(1+1e-13))
        # v and l are independent real balls -> tight complex ball
        di=(W[0]+La*1j).inv(); C=[di]
        for m in range(1,M+1):
            t=W[1]*C[m-1]
            for j in range(2,m+1): t=t+W[j]*C[m-j]
            C.append(-(t*di))
        if axis:
            pw=a-amin; k=sb**(1-a); sc=iv(k*ylo[I]**pw*(1-1e-13),k*yhi[I]**pw*(1+1e-13))
        else: sc=iv(l1**(a-1)*(1-1e-13),np.maximum(l0,1e-300)**(a-1)*(1+1e-13))
        sc=sc*g*(a/(np.pi*sb)*(1+0.))
        for m in range(M+1): put(tot,m,I,C[m]*sc)
    k0=tot[0].real.hi(); S=k0**2*(NM[0]+TAIL)
    for m in range(1,M+1): S=S+.5*NM[m]*tot[m].hi()**2
    S=np.where(dead,0,S)
    if axis:
        # int r dr dp (r sin p)^{-2ex}; -2ex=2amin-2; sin p>=p*sin(p1)/p1
        assert (p1<1).all()
        k=(np.sin(p1)/p1)**(-2*ex); q1=2*amin-1
        area=k*(p1**q1-p0**q1)/q1*(r1**(2*amin)-r0**(2*amin))/(2*amin)*(1+1e-10)
    else: area=(r1**2-r0**2)/2*(p1-p0)*(1+1e-10)
    return 2*S*area/rho*(1+1e-12)
def put(tot,m,I,x):
    t=tot[m]; y=B(t.m[I],t.r[I])+x; t.m[I]=y.m; t.r[I]=y.r
def far(R):
    """zeta with |zeta-1|>R: only wedges; rays of different beta are disjoint there"""
    tot=0
    for j,(bd,w) in enumerate(zip(BE,WT[len(BS):])):
        be=bd*np.pi/180;a=np.pi/(2*np.pi-2*be); gm=3*max(w)/1000/(1-T1); L=R-1
        # |W|<=(1+T0)^a, S<= (N0+TAIL_all)*sup_w K^2 <= N0*sup K^2
        Wm=(1+T0)**a; assert L**a>2*Wm
        sup2=(gm*a*Wm/(np.pi*np.sin(be)*(1-Wm/L**a)**2))**2  # K<=sqrt(sup2)*l^{-a-1}
        tot+=NM[0]*sup2*2*(1-T1)*np.sin(be)*L**(-2*a-1)/(2*a+1)/(2*Y/(1+Y)-E)
    return tot*(1+1e-10)
def run(target,verbose=True):
    R0,R1=1e-5,14.
    # disc families end at |zeta+b|<b+1 -> |zeta-1|<=2b+2<=12<R1
    assert 2*max(BS)+2<R1
    # rays disjoint beyond R1: distance between rays of angle beta_i<beta_j at distance L: L sin(15deg)-(1-T1) >0
    assert (R1-1)*np.sin(np.pi/12)>1-T1+.5
    bnd=np.array([0,*[1e-3*2**(k/1.) for k in range(5)],.03])
    rr=np.concatenate([[0.],np.exp(np.linspace(np.log(R0),np.log(R1),330))])
    ang=np.unique(np.r_[np.linspace(.03,np.pi,140),[np.pi-b*np.pi/180 for b in BE],np.pi/2])
    out=[]
    def mesh(rr,pp):
        a,b=np.meshgrid(np.arange(len(rr)-1),np.arange(len(pp)-1),indexing='ij');a=a.ravel();b=b.ravel()
        return [rr[a],rr[a+1],pp[b],pp[b+1]]
    parts=[(mesh(rr,bnd),True),(mesh(rr[:2],ang),True) ,(mesh(rr[1:],ang),False)]
    total=far(R1); print('far',total)
    # first ring at larger angles: treat with the axis scaling too, splitting at p<1; for p>=1 y>=r sin
    for (c,ax) in parts:
        if ax and c[3].max()>1:
            total+=ring0(R0); continue
        val=ev(c,ax)
        for it in range(40):
            Sx=val.sum(); 
            if len(val)>1.5e6 : break
            # split the cells with the largest values
            idx=np.argsort(val)[::-1]; cs=np.cumsum(val[idx]); k=np.searchsorted(cs,.6*Sx)+1; I=idx[:k]; K=idx[k:]
            a,b,p,q=[x[I] for x in c]; rm=np.sqrt(a*b) if (a>0).all() else (a+b)/2; pm=(p+q)/2
            new=[np.r_[a,rm,a,rm],np.r_[rm,b,rm,b],np.r_[p,p,pm,pm],np.r_[pm,pm,q,q]]
            nv=ev(new,ax); c=[np.r_[x[K],y] for x,y in zip(c,new)]; val=np.r_[val[K],nv]
            print('  it',it,len(val),'sum %.5f'%(val.sum()),flush=True)
            if Sx-val.sum()<4e-3: break
        total+=val.sum(); print('axis' if ax else 'main',val.sum(),flush=True)
    total+=0
    print('S <=',total,'PROVED' if total<=target else 'not proved'); return total
def ring0(R0_):
    # tiny disc |zeta-1|<R0, angles p in (.03,pi). crude bound with y>=r sin p, on dyadic r handled by scaling
    # on p>.03: only wedge factors l^{a-1}<= (r sin p)^{a-1}: use K<=T*(r)^{amin-1}
    amin=np.pi/(2*np.pi-2*BE[0]*np.pi/180); r=R0_
    # wedge boundary: v<1 on zeta near 1 forces p<=pi-beta, so sin p>=min(sin .03, sin beta)
    sp=np.sin(.03); T=0
    for b,w in zip(BS,WT): T+=3*max(w)/1000/(1-T1)/(2*np.pi*(b+T1))*(2*(b+1+r)/(1-r-T0)+1)
    for bd,w in zip(BE,WT[len(BS):]):
        be=bd*np.pi/180;a=np.pi/(2*np.pi-2*be)
        # Re(1/(W+iL))<=1/Re W ; Re W>=|W|cos(a*asin(T0/T1))>=(T1-T0)^a*cos(...)
        reW=(T1-T0)**a*np.cos(a*np.arcsin(T0/T1)); T+=3*max(w)/1000/(1-T1)*a*sp**(a-1)/(np.pi*np.sin(be)*reW)
    val=2*NM[0]*T**2*np.pi*r**(2*amin)/(2*amin)/(2-1/(1-r)-E)
    print('ring0',val); return val*(1+1e-10)
def ev(c,ax,ch=20000):
    return np.concatenate([cells(*[x[i:i+ch] for x in c],ax) for i in range(0,len(c[0]),ch)])
if __name__=="__main__":
    import sys; t=time.time(); total=run(1.); print('time',time.time()-t); sys.exit(0 if total<=1 else 1)
