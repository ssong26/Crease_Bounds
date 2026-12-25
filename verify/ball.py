"""Vectorised ball arithmetic (midpoint-radius, float64 / complex128). Every operation enlarges the radius
by a bound on the rounding error (relative 1e-15 of the midpoint, inflated radii)."""
import numpy as np
U=1e-15; INF=1+1e-13
class B:
    __slots__=('m','r'); __array_priority__=1000
    def __init__(s,m,r=0.): s.m=np.asarray(m); s.r=np.broadcast_to(np.asarray(r,dtype=float),s.m.shape) if np.shape(r)!=s.m.shape else np.asarray(r,dtype=float)
    def __add__(s,o):
        o=b(o);m=s.m+o.m;return B(m,(s.r+o.r)*INF+U*abs(m)+1e-300)
    __radd__=__add__
    def __neg__(s): return B(-s.m,s.r)
    def __sub__(s,o): return s+(-b(o))
    def __rsub__(s,o): return b(o)+(-s)
    def __mul__(s,o):
        o=b(o);m=s.m*o.m;return B(m,(abs(s.m)*o.r+abs(o.m)*s.r+s.r*o.r)*INF+U*abs(m)+1e-300)
    __rmul__=__mul__
    def inv(s):
        a=abs(s.m)*(1-1e-15);assert np.all(a>s.r),'division by ball containing 0'
        m=1/s.m;return B(m,s.r/(a*(a-s.r))*INF*(1+1e-12)+U*abs(m)+1e-300)
    def __truediv__(s,o): return s*b(o).inv()
    def __rtruediv__(s,o): return b(o)*s.inv()
    def __getitem__(s,i): return B(s.m[i],s.r[i])
    def sum(s,axis=None):
        n=s.m.size if axis is None else s.m.shape[axis]
        m=s.m.sum(axis=axis);return B(m,(s.r.sum(axis=axis)+abs(s.m).sum(axis=axis)*U*(n+2))*(INF+1e-12)+1e-300)
    def reshape(s,*a): return B(s.m.reshape(*a),np.array(s.r).reshape(*a))
    def swap(s,a,c): return B(np.swapaxes(s.m,a,c),np.swapaxes(s.r,a,c))
    def up(s): return (abs(s.m)+s.r)*(1+1e-14)     # upper bound of |x|
    def hi(s): return s.m.real+s.r+1e-15*(abs(s.m)+s.r)
    def lo(s): return s.m.real-s.r-1e-15*(abs(s.m)+s.r)
    @property
    def shape(s): return s.m.shape
def b(x): return x if isinstance(x,B) else B(np.asarray(x,dtype=complex if np.iscomplexobj(x) else float),0.)
def cat(l,axis=0): return B(np.concatenate([x.m for x in l],axis),np.concatenate([np.array(x.r) for x in l],axis))
def stack(l,axis=0): return B(np.stack([x.m for x in l],axis),np.stack([np.array(x.r) for x in l],axis))
def einsum(sub,x,y):
    """contraction with len n<=~64 : error bound via absolute values"""
    x,y=b(x),b(y);m=np.einsum(sub,x.m,y.m);ax,ay=abs(x.m),abs(y.m)
    r=np.einsum(sub,ax,y.r)+np.einsum(sub,x.r,ay+y.r)
    return B(m,r*(INF+1e-12)+np.einsum(sub,ax,ay)*1e-14+1e-300)
def _elem(f,fb,x):   # f analytic, |f'|<=fb on ball
    m=f(x.m);return B(m,fb(x)*x.r*INF+4e-15*(abs(m)+1)*1.0)
def exp(x):
    x=b(x);m=np.exp(x.m);return B(m,abs(m)*np.expm1(x.r)*(1+1e-12)+4e-15*abs(m))
def sincos(x):
    x=b(x); g=np.cosh(abs(np.imag(x.m))+x.r)*(1+1e-12)  # |sin|,|cos|<=cosh(Im)
    s,c=np.sin(x.m),np.cos(x.m);return B(s,g*x.r+4e-15*g),B(c,g*x.r+4e-15*g)
