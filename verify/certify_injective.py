"""The value lambda_c <= 0.913 mentioned after Theorem 8 of the paper.  Ball arithmetic (python-flint).
Checks  R - V + V' >= 1.5 p  with V''=-p, V=0 for tau>=tau0, then linear tail with V'=2K."""
from flint import arb, ctx, fmpq
import sys
ctx.prec=100
num=int(sys.argv[1]) if len(sys.argv)>1 else 913
lam=fmpq(num,1000); lamb=arb(lam); s=lamb**2+lamb**-2; K=lamb**-2-lamb**2
def dlow(T,nu):   # d(t) >= this for every |nu|<1, T=t^2
    nu=arb(nu); return s+2*nu*T-(s+2*nu)/(1-nu*nu)
def best(T):      # floating choice of nu maximising the bound (any value is legitimate)
    Tf=float(T.mid()); sf=float(s.mid()); lo,hi=-.999999,.999999
    f=lambda n: sf+2*n*Tf-(sf+2*n)/(1-n*n)
    for _ in range(200):
        a=lo+(hi-lo)/3;b=hi-(hi-lo)/3
        if f(a)<f(b): lo=a
        else: hi=b
    return dlow(T,(lo+hi)/2)
def g(T): return K*(T-1-T.log())            # K(t^2-1-2 tau)
# (a) R>=0 for T in [0.8,1.2]: d>=2 nu delta - s nu^2 - nu^2(s nu^2+2nu)/(1-nu^2), nu=delta/s, |delta|<=0.2
corr=(arb('0.04')/s+arb('0.4')/s)/s**2/(1-arb('0.04')/s**2)
assert 1/s-corr-K/arb('1.6')>0
# (b) R>=0 for T>=1.2: concave in T for fixed nu, so end points suffice; last piece has slope 2nu-K>0
for nu,a,b in (('0.1','1.2','1.5'),('0.2','1.5','2'),('0.35','2','3')):
    for T in (a,b): assert dlow(arb(T),nu)-g(arb(T))>0
T=arb(3); nu='0.5'; assert dlow(T,nu)-K*(T-1)>0 and 2*arb(nu)-K>0
# (c) tau<0
h=fmpq(1,2000); tau=fmpq(-11,100)            # e^{-0.22}=0.8025>0.8: R>=0 and V=0 on [tau0,0]
assert (arb(2*tau)).exp()>arb('0.8')
V=arb(0); Vp=arb(0); n=0; worst=None
while True:
    l=tau-h
    low=best(arb(2*tau).exp())-g(arb(2*l).exp())-V+Vp      # lower bound on the whole cell [l,tau]
    if Vp>=2*K:
        # linear tail with slope Vp>=2K: R-V+V' is non-increasing in tau
        assert best(arb(2*tau).exp())-g(arb(2*tau).exp())-V+Vp>0; print('lambda',float(lamb.mid()),'PROVED, tail starts at tau =',float(arb(tau).mid()),'cells',n); break
    p=float(low.lower())/1.5*(1-1e-9)
    if not (low>0) or p<=0: print('lambda',float(lamb.mid()),'not proved at tau',float(arb(tau).mid()),'V\'/2K=',float((Vp/(2*K)).mid())); break
    p=arb(p); assert low-arb('1.5')*p>=0
    V=V-Vp*arb(h)-p*arb(h)**2/2; Vp=Vp+p*arb(h); tau=l; n+=1
    V=arb(V.mid(),V.rad()); 
