"""Rigorous check:  lambda^4*A + B < 0  for the corrected map psi o M^{-1}  (Proposition 12 of the paper)."""
import numpy as np, sys, time
from fractions import Fraction
from flint import arb, ctx
from ball import *
LAM=sys.argv[2] if len(sys.argv)>2 else '0.647'
d=np.load(sys.argv[1]);sk,tk,c1,c2,h=d['sk'],d['tk'],d['c1'],d['c2'],float(d['h'])
N=int(sys.argv[3]) if len(sys.argv)>3 else 14; RHO=float(sys.argv[4]) if len(sys.argv)>4 else 2.5
EPS=4*RHO**(-(2*N-1))/(RHO-1)*(1+1e-10)      # GL error on [0,1] for |f|<=1 on Bernstein ellipse
ctx.prec=120
def ab(x): m=float(x.mid());return m,float((abs(x-arb(m))).upper())*(1+1e-10)+1e-300
nd=[arb.legendre_p_root(N,k,weight=True) for k in range(N)][::-1]
X=[ab((1+z[0])/2) for z in nd];WW=[ab(z[1]/2) for z in nd]
gx=B(np.array([x[0] for x in X]),np.array([x[1] for x in X]));gw=B(np.array([x[0] for x in WW]),np.array([x[1] for x in WW]))
pm=ab(arb.pi()/2);PI2=B(np.array(pm[0]),np.array(pm[1])); lm=ab(arb(LAM)**4);L4=B(np.array(lm[0]),np.array(lm[1]))
ns,nt=len(sk)-1,len(tk)-1; ds=np.diff(sk);dt=np.diff(tk)   # dyadic: exact
assert sk[ns]>0 and tk[0]==0 and tk[-1]==1 and (sk==0).sum()==1
i0=int(np.where(sk==0)[0][0])
# --- structural constraints of the control net (exact)
assert np.all(c1[:2*i0+2,-1]==-1) and np.all(c1[:,0]==0) and np.all(c1[0]==c1[1])
assert np.all(c1[-2:]==0) and np.all(c2[-2:]==0)
def bez(c,ax):      # double-knot cubic -> Bezier control points; c ball
    n=ns if ax==0 else nt; H=ds if ax==0 else dt
    if ax==1: c=c.swap(0,1)
    J=[c[0]]+[(c[2*i]*H[i]+c[2*i+1]*H[i-1])/b(np.array(H[i-1]+H[i])) for i in range(1,n)]+[c[2*n+1]]
    P=stack([stack([J[i],c[2*i+1],c[2*i+2],J[i+1]]) for i in range(n)])   # n,4,other
    return P
def net(c):
    P=bez(c,0)                       # ns,4,Nt
    Q=P.reshape(ns*4,-1); Q=bez(Q,1) # nt,4,ns*4
    Q=B(np.moveaxis(Q.m,2,0),np.moveaxis(np.array(Q.r),2,0)).reshape(ns,4,nt,4)
    return B(np.moveaxis(Q.m,2,1),np.moveaxis(np.array(Q.r),2,1))   # ns,nt,4,4
C2=b(c2); d0=b(np.array(ds[0]))/3.
def setC2(eps):
    m=c2.copy();r=np.zeros_like(c2)
    m[IA,-1]+=eps.m;r[IA,-1]+=eps.r+1e-15*abs(m[IA,-1])
    C=B(m,r); row=C[0]+(C[0]+h)*d0       # tip condition W_s(s0)=W(s0)+h
    C.m[1]=row.m; C.r[1]=row.r; return C
IA=2*i0+8; assert IA<len(c2)-2
from math import comb,factorial
def bas(x,p):       # Bernstein basis of degree p
    y=1.-x; pw=lambda t,k: b(np.ones(x.shape)) if k==0 else (t if k==1 else pw(t,k-1)*t)
    return stack([float(comb(p,k))*(pw(x,k)*pw(y,p-k)) for k in range(p+1)],-1)
def nets(P):        # derivative nets D[a][c] w.r.t. LOCAL coordinates (x,y) in [0,1]
    D=[[None]*4 for _ in range(4)]
    for a in range(4):
        for c in range(4):
            Q=P
            for q in range(a): Q=(Q[:,:,1:,:]-Q[:,:,:-1,:])*float(3-q)
            for q in range(c): Q=(Q[:,:,:,1:]-Q[:,:,:,:-1])*float(3-q)
            D[a][c]=Q
    return D
def ev(D,a,c,es,x,ks,y):
    """local derivative (a,c) on tensor grid; Taylor-centred enclosure if x,y have non-negligible radius"""
    x0,y0=B(x.m),B(y.m); rx,ry=x.r,y.r
    def val(k,l):
        t=einsum('ip,ikpq->ikq',bas(x0,3-k),D[k][l][es]); return einsum('ijq,jq->ij',t[:,ks],bas(y0,3-l))
    v=val(a,c); r=np.array(v.r)
    for k in range(4-a):
        for l in range(4-c):
            if k+l==0 : continue
            fx=(rx**k)[:,None] if k else np.ones((len(rx),1)); fy=(ry**l)[None] if l else np.ones((1,len(ry)))
            if fx.max()*fy.max()==0.: continue
            r=r+val(a+k,c+l).up()*fx*fy/(factorial(k)*factorial(l))*(1+1e-12)
    return B(v.m,r)
def fields(D1,D2,es,x,ks,y,core=False,second=True):
    """es,ks integer arrays (elements); x,y balls. Returns F and dF/ds on the tensor grid."""
    hs=B(1/ds[es],2e-16/ds[es])[:,None]; ht=(B(1/dt[ks],2e-16/dt[ks])/PI2)[None,:]
    E=lambda D,a,c: ev(D,a,c,es,x,ks,y)
    s=b(sk[es])+x*ds[es]; th=(b(tk[ks])+y*dt[ks])*PI2
    q=exp(-s)[:,None]; sn,cs=sincos(th);sn,cs=sn[None],cs[None]
    U,Us,Ut,Ws,Wt=E(D1,0,0),E(D1,1,0)*hs,E(D1,0,1)*ht,E(D2,1,0)*hs,E(D2,0,1)*ht
    F=[sn+U+Us,cs+Ut,q*Ws-cs,sn+q*Wt]
    J=F[0]*F[3]-F[1]*F[2]
    Uss,Ust,Wss,Wst=E(D1,2,0)*hs*hs,E(D1,1,1)*hs*ht,E(D2,2,0)*hs*hs,E(D2,1,1)*hs*ht
    G=[Us+Uss,Ust,q*(Wss-Ws),q*(Wst-Wt)]
    Js=G[0]*F[3]+F[0]*G[3]-G[1]*F[2]-F[1]*G[2]
    return s,th,F,J,Js
# ---------- ellipse boxes
NA,NR=int(sys.argv[5]) if len(sys.argv)>5 else 64,6
ph=(np.arange(NA)+.5)*2*np.pi/NA
ell=B(.5+.25*(RHO*np.exp(1j*ph)+np.exp(-1j*ph)/RHO),np.full(NA,.25*(RHO+1/RHO)*np.pi/NA*(1+1e-6)+1e-12))
rb=B(((np.arange(NR)+.5)/NR).astype(float),np.full(NR,.5/NR+1e-12))
def tile(n,x): return np.repeat(np.arange(n),x.shape[0]),B(np.tile(x.m,n),np.tile(np.array(x.r),n))
allk,gy=tile(nt,gx); wt=B(np.repeat(dt,N),0.)*B(np.tile(gw.m,nt),np.tile(np.array(gw.r),nt))*PI2
rk,ry=tile(nt,rb); ek,ey=tile(nt,ell)
dth=dt*PI2.m*(1+1e-14)
def run(eps,final=False,verbose=False):
    N1,N2=net(b(c1)),net(setC2(eps)); P1,P2=nets(N1),nets(N2)
    # --- (i) suprema on complex ellipses
    supJt=np.zeros((ns,nt));supJst=np.zeros((ns,nt));supJs_=np.zeros((ns,nt));supJss=np.zeros((ns,nt)); FT=[];FS=[]
    for e in range(ns):
        es=np.full(NR,e); _,_,F,J,Js=fields(P1,P2,es,rb,ek,ey); FT.append((F,J,Js))
        supJt[e]=(J-1.).up().reshape(NR,nt,NA).max((0,2)); supJst[e]=Js.up().reshape(NR,nt,NA).max((0,2))
        es=np.full(NA,e); _,_,F,J,Js=fields(P1,P2,es,ell,rk,ry); FS.append((F,J,Js))
        supJs_[e]=(J-1.).up().reshape(NA,nt,NR).max((0,2)); supJss[e]=Js.up().reshape(NA,nt,NR).max((0,2))
    if verbose: print('sup|J-1| on ellipses: theta %.3f  s %.3f'%(supJt.max(),supJs_.max()))
    print(supJt.max(1).round(3),supJs_.max(1).round(3)) if verbose else 0
    assert supJt.max()<.9 and supJs_.max()<.9
    # J integrand for theta-GL: use J-1 (constant integrates exactly)
    def totals(es,x,cum=False):
        s,th,F,J,Js=fields(P1,P2,es,x,allk,gy)
        I=((J-1.)*wt).reshape(len(es),nt,N).sum(2); I=B(I.m,I.r+EPS*supJt[es]*dth)
        K=(Js*wt).reshape(len(es),nt,N).sum(2); K=B(K.m,K.r+EPS*supJst[es]*dth)
        return s,th,F,J,Js,I,K
    xs_e=np.repeat(np.arange(ns),N); xs=B(np.tile(gx.m,ns),np.tile(np.array(gx.r),ns))
    s,th,F,J,Js,I,K=totals(xs_e,xs)
    al=I.sum(1)/PI2; als=K.sum(1)/PI2        # a-1, a_s
    supa=supJs_@dth/pm[0]*(1+1e-12); supas=supJss@dth/pm[0]*(1+1e-12)
    # tip slice
    _,_,F0,J0,_,I0,_=totals(np.array([0]),b(np.array([0.]))); al0=I0.sum(1)/PI2
    # kappa^2 e^{2s} - e^{2s} = al0 e^{2s0} + int 2(a-1)e^{2s}
    e2=exp(2.*s); el=exp(2.*b(sk))
    esup=np.exp(2*np.maximum(np.abs(sk[:-1]+ds*(.5+.25*(RHO+1/RHO))),0)*np.sign(sk[:-1]+ds*(.5+.25*(RHO+1/RHO))))*(1+1e-10)
    inc=(2.*al*e2*B(np.repeat(ds,N),0.)*B(np.tile(gw.m,ns),np.tile(np.array(gw.r),ns))).reshape(ns,N).sum(1)
    inc=B(inc.m,inc.r+EPS*2*supa*esup*ds)
    Kd=[ (al0*el[0:1])[0] ]
    for e in range(ns): Kd.append(Kd[-1]+inc[e])
    defect=Kd[-1]
    if not final: return defect
    Kedge=stack(Kd)
    # sub-integrals in s
    k2=[]
    for e in range(ns):
        X=xs[e*N:(e+1)*N]; sub=(X[:,None]*gx[None,:]).reshape(N*N)
        a_=totals(np.full(N*N,e),sub)[5].sum(1)/PI2; ss=b(sk[e])+sub*ds[e]
        v=(2.*a_*exp(2.*ss)).reshape(N,N)*gw[None]; v=v.sum(1)*X*ds[e]; v=B(v.m,v.r+EPS*2*supa[e]*esup[e]*ds[e])
        k2.append((Kedge[e]+v)/e2[e*N:(e+1)*N]+1.)
    k2=cat(k2)
    # sub-integrals in theta: C(theta)=int_0^theta (J-1), CS
    zer=b(np.zeros((ns*N,1)))
    def cumul(I): 
        out=[zer[:,0]]
        for k in range(nt-1): out.append(out[-1]+I[:,k])
        return stack(out,1)
    CE,CSE=cumul(I),cumul(K)
    sk_=np.repeat(np.arange(nt),N*N); sy=(gx[:,None]*gx[None,:]).reshape(N*N); sy=B(np.tile(sy.m,nt),np.tile(np.array(sy.r),nt))
    Cp,CSp=[],[]
    for e in range(ns):
        _,_,_,Jb,Jsb=fields(P1,P2,xs_e[e*N:(e+1)*N],xs[e*N:(e+1)*N],sk_,sy)
        fac=(b(dt)*PI2)[:,None]*gx[None,:]
        q1=((Jb-1.).reshape(N,nt,N,N)*gw).sum(3)*fac[None]; q2=(Jsb.reshape(N,nt,N,N)*gw).sum(3)*fac[None]
        Cp.append(B(q1.m,q1.r+EPS*(supJt[e]*dth)[None,:,None])); CSp.append(B(q2.m,q2.r+EPS*(supJst[e]*dth)[None,:,None]))
    CJ=(cat(Cp)+CE[:,:,None]).reshape(ns*N,nt*N); CS=(cat(CSp)+CSE[:,:,None]).reshape(ns*N,nt*N)
    def dens(F,J,a,as_,k2,CJ,CS,th):
        """J|F_i N|^2-1 for the two rows;   Ts = d(theta-hat)/ds"""
        Ts=CS/a-(CJ+th)*as_/(a*a)
        ka=k2/(a*a); out=[]
        for f,g in ((F[0],F[1]),(F[2],F[3])):
            u=f*J/a-g*Ts*1.0*b(1.)          # J*(F N) col r = k*(f J/a - g Ts) ; divide by J at the end
            out.append(((f/a-g*Ts/J)*(f/a-g*Ts/J)*k2*J+ (g*g)*(a*a)/(k2*J))-1.)
        return out,Ts
    a=(al+1.)[:,None]
    o,Ts=dens(F,J,a,als[:,None],k2[:,None],CJ,CS,th[None])
    W=(e2*B(np.repeat(ds,N),0.)*B(np.tile(gw.m,ns),np.tile(np.array(gw.r),ns)))[:,None]*wt[None]
    # tip slice: Ts=0, kappa^2=a const, weight e^{2 s0}/2
    a0=(al0+1.)[:,None]; oc,_=dens(F0,J0,a0,b(np.zeros((1,1))),a0,b(np.zeros((1,nt*N))),b(np.zeros((1,nt*N))),th[None]*0.)
    Wc=(el[0]*.5)*wt[None]
    # --- error suprema for the energy density
    MT=np.zeros((2,ns,nt));MS=np.zeros((2,ns,nt));MC=np.zeros((2,nt))
    ab_=lambda v:B(np.zeros_like(v),v)
    for e in range(ns):
        sl=B(sk[e]+ds[e]*rb.m,ds[e]*rb.r+1e-14)
        # real s boxes: a, a_s from real theta integration bounds
        _,_,_,Jr,Jsr=fields(P1,P2,np.full(NR,e),rb,rk,ry)
        ja=((Jr-1.).up().reshape(NR,nt,NR).max(2)@dth); js=(Jsr.up().reshape(NR,nt,NR).max(2)@dth)
        aa=1.+ab_(ja/pm[0]*(1+1e-10)); aS=ab_(js/pm[0]*(1+1e-10))
        kd=(Kedge[e].up()+2*(ja.max()/pm[0])*ds[e]*np.exp(2*sk[e+1]))*np.exp(-2*sk[e])*(1+1e-9); kk=1.+ab_(np.full(NR,kd))
        th_e=ab_(np.full(nt*NA,pm[0]+dth.max()*RHO)); F_,J_,Js_=FT[e]
        cj=ab_(np.repeat((np.concatenate([[0],np.cumsum((Jr-1.).up().max(0).reshape(nt,NR).max(1)*dth)[:-1]])+RHO*dth*supJt[e])*(1+1e-10),NA))
        cs_=ab_(np.repeat((np.concatenate([[0],np.cumsum(Jsr.up().max(0).reshape(nt,NR).max(1)*dth)[:-1]])+RHO*dth*supJst[e])*(1+1e-10),NA))
        o2,_=dens(F_,J_,aa[:,None],aS[:,None],kk[:,None],cj[None],cs_[None],th_e[None])
        for c in (0,1): MT[c,e]=o2[c].up().reshape(NR,nt,NA).max((0,2))*np.exp(2*sk[e+1])*(1+1e-9)
        # complex s
        F_,J_,Js_=FS[e]; e0=.25*(RHO+1/RHO); far=np.exp(2*ds[e]*(e0-.5))
        aa=1.+ab_(np.full(NA,supa[e]));aS=ab_(np.full(NA,supas[e]))
        kd=(Kedge[e].up()*np.exp(-2*sk[e])+2*supa[e]*ds[e]*(e0+.5))*far*(1+1e-9);kk=1.+ab_(np.full(NA,kd))
        if kd>.9 or supa[e]>.9: raise SystemExit('ellipse too large')
        thb=(b(tk[rk])+ry*dt[rk])*PI2
        cj=ab_(np.full(nt*NR,supJs_[e]@dth*(1+1e-10)));cs_=ab_(np.full(nt*NR,supJss[e]@dth*(1+1e-10)))
        o2,_=dens(F_,J_,aa[:,None],aS[:,None],kk[:,None],cj[None],cs_[None],thb[None])
        for c in (0,1): MS[c,e]=o2[c].up().reshape(NA,nt,NR).max((0,2))*esup[e]
    # tip slice, complex theta
    _,_,Fz,Jz,_=fields(P1,P2,np.array([0]),b(np.array([0.])),ek,ey)
    a0b=1.+ab_(np.array([[al0.up()[0]]])); oz,_=dens(Fz,Jz,a0b,b(np.zeros((1,1))),a0b,b(np.zeros((1,nt*NA))),b(np.zeros((1,nt*NA))),b(np.zeros((1,nt*NA))))
    res=[]
    for c in (0,1):
        q=(o[c]*W).sum()+(oc[c]*Wc).sum()
        er=EPS*((MT[c]+MS[c])*ds[:,None]*dth[None]).sum()+EPS*(oz[c].up().reshape(nt,NA).max(1)*dth).sum()*np.exp(2*sk[0])
        res.append(B(q.m,q.r+er*(1+1e-9))); print('  comp',c,'value',float(q.m),'rounding+nested rad',float(q.r),'GL err',er)
    # --- injectivity data
    top=np.array([nt-1]);one=b(np.array([1.]))
    _,_,Fq,_,_=fields(P1,P2,np.array([i0-1]),b(np.array([.5])),top,one); assert Fq[2].lo()[0,0]>0   # contact face rises away from the tip (sign constant since J>0)
    _,_,Fq,_,_=fields(P1,P2,np.array([0]),b(np.array([.5])),np.array([0]),b(np.array([0.]))); assert Fq[2].hi()[0,0]<0
    M=40; xb=B((np.arange(M)+.5)/M,np.full(M,.5/M+1e-12)); mn=1e9
    for e in range(i0,ns):
        _,_,Fq,_,_=fields(P1,P2,np.full(M,e),xb,top,one); l=Fq[0].lo()
        if e==i0:
            cc=N1[e,nt-1,:,3]+1.; print('  first free Bezier coefficients of psi1/R:',cc.m); assert cc.lo()[2]>0 and cc.lo()[3]>cc.hi()[2] and np.all(abs(cc.m[:2])<=cc.r[:2]+1e-15)
        else: mn=min(mn,l.min()); assert l.min()>0
    print('  min d(psi1)/dR on the free surface beyond first element:',mn,' sup|J-1| (ellipses):',max(supJt.max(),supJs_.max()),'max|Ts|',Ts.up().max())
    return res
T0=time.time()
z=lambda v:B(np.array(float(v)),np.array(0.))
D0=run(z(0.),verbose=True);D1=(run(z(2.**-7))-D0)*128.; eps=-D0/D1
print('area defect D0',float(D0.m),float(D0.r),'dD/deps',float(D1.m),'eps',float(eps.m),'+/-',float(eps.r),'t',time.time()-T0,flush=True)
RA,RB=run(eps,final=True)
print('A in',RA.lo(),RA.hi());print('B in',RB.lo(),RB.hi())
T=L4*RA+RB; print('lambda=%s : lambda^4 A + B <= %.6e'%(LAM,T.hi()),'==> PROVED' if T.hi()<0 else 'not proved')
print('critical stretch >=',(-RB.hi()/RA.hi())**.25,'time',time.time()-T0)
sys.exit(0 if T.hi()<0 else 1)
