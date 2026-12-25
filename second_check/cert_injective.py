# Independent certificate for the value 0.913 mentioned after Theorem 8. Own outward-rounded float intervals, own grid, exact d via Newton-free golden dual, p = theta*max.
import math,sys
def lo(x,k=8): return x-abs(x)*k*2.3e-16-1e-300
def hi(x,k=8): return x+abs(x)*k*2.3e-16+1e-300
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=a; s.b=a if b is None else b
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(lo(s.a+o.a),hi(s.b+o.b))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(lo(min(p)),hi(max(p)))
    __rmul__=__mul__
    def inv(s): assert s.a>0 or s.b<0; return I(lo(1/s.b),hi(1/s.a))
def exp(x): return I(lo(math.exp(x.a),16),hi(math.exp(x.b),16))
num=int(sys.argv[1]);step=int(sys.argv[2]);theta=float(sys.argv[3])
lam=I(lo(num/1000),hi(num/1000)); L2=lam*lam; iL2=L2.inv(); s=L2+iL2; K=iL2-L2
sf=(s.a+s.b)/2
def dual(T,n): return s+2*n*T-(s+2*n)*(1-I(n)*I(n)).inv()
def nuopt(T):  # d/dn: T(1-n^2)^2 = 1+s n+n^2  -> bisection
    f=lambda n:T*(1-n*n)**2-(1+sf*n+n*n); a,b=-1+1e-12,1-1e-12   # decreasing at optimum of the concave dual
    for _ in range(80):
        m=(a+b)/2
        if f(m)>0:a=m
        else:b=m
    return (a+b)/2
def R(t0,t1):   # lower bound of R on tau in [t0,t1]: T=e^{2tau}; dual is affine in T, -K(T-1-2tau) monotone pieces
    T=exp(I(lo(2*t0),hi(2*t1))); n=nuopt((T.a+T.b)/2)
    # for fixed n: s+2nT-c-K(T-1)+2K tau is CONCAVE in T => min at the end points
    best=None
    for t in (t0,t1):
        Te=exp(I(2*t)); v=(dual(Te,n)-K*(Te-1)+2*K*I(t)).a
        best=v if best is None else min(best,v)
    return best
# tau near 0: third-order remainder. d >= delta^2/s-corr, T-1-log T = delta^2*int_0^1 (1-u)/(1+u delta)^2 du <= delta^2*f(T)/delta^2 at left end
D=.02
def near(dl): # |delta|<=dl
    x=I(dl); c=(x*x+2*x)*s.inv()*(s*s).inv()*(1-x*x*(s*s).inv()).inv()
    left=I((1-dl)); f=(left-1-I(lo(math.log(left.a)),hi(math.log(left.b))))*(x*x).inv()
    return (s.inv()-c-K*f).a
assert near(D)>0; ok=True
t=math.log(1+D)/2-1e-6
while t<3: 
    ok&=R(t,t+2e-3)>0 ; t+=2e-3*(1-1e-9)
# tau>=3 : nu=.5 slope 2*.5-K>0 in T, log dropped
Te=exp(I(5.99)); ok&=(dual(Te,.5)-K*(Te-1)).a>0 and (1-K).a>0
t=-(-math.log(1-D)/2-1e-6); n=0
while t>-.111: ok&=R(t-1e-3,t+1e-9)>0; t-=1e-3
print('R>=0 for tau>=-0.11:',ok)
h=1/step; tau=-.11; V=I(0.);W=I(0.);n=0   # W=V'
while True:
    if W.a>=2*K.b:
        fin=(I(R(tau-1e-12,tau+1e-12))-V+W).a; print(num/1000,'PROVED' if ok and fin>0 else 'FAIL','tail from',round(tau,3),'cells',n,'margin',round(fin,4)); break
    # on cell -V+V' = -V0+W0+(W0+p)... >= -V0+W0 (V increasing in tau, V' decreasing in tau)
    low=(I(R(lo(tau-h),hi(tau)))-V+W).a; p=theta*low/1.5
    if p<=0: print(num/1000,'not proved, stops at tau',round(tau,3),"V'/2K",round(W.a/(2*K.a),3)); break
    assert (I(low)-1.5*I(p)).a>=0
    H=I(tau)-I(tau-h); V=V-W*H-I(p)*H*H*.5; W=W+I(p)*H; tau-=h; n+=1
