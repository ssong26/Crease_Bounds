#!/usr/bin/env python3
"""Rigorous check of the 7x7 matrix inequality with state (tau,theta,e), e=eta_2/y (Proposition 11 of the paper).
usage: verify5.py certificate.json [processes]
First-order Taylor models with explicit remainders; float64 rounding covered by 1e-15 relative allowances;
exp/sin/cos assumed accurate to 4e-15; eigvalsh to 1e-12*(1+sum|m_ij|)."""
import os
for v in('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'):os.environ.setdefault(v,'1')
import numpy as np, json, sys, time
from fractions import Fraction as Fr
from multiprocessing import Pool
E=1e-15; UP=1+1e-12
FN=dict(pi=1,A=1,B=-1,W=1,X=-1,G1=-1,G2=1,p=1)
def bpoly(kn):
    """cubic B-splines on clamped knots: list over cells c of {i: 4 power coefficients in (x-kn[c])}, exact"""
    k=[kn[0]]*3+list(kn)+[kn[-1]]*3;out=[]
    for c in range(len(kn)-1):
        m=c+3;x0=kn[c];N={m:[Fr(1)]}
        for d in range(1,4):
            M={}
            for i in range(m-d,m+1):
                p=[Fr(0)]*(d+1)
                if i in N and k[i+d]!=k[i]:
                    w=k[i+d]-k[i]
                    for q,v in enumerate(N[i]):p[q]+=v*(x0-k[i])/w;p[q+1]+=v/w
                if i+1 in N and k[i+d+1]!=k[i+1]:
                    w=k[i+d+1]-k[i+1]
                    for q,v in enumerate(N[i+1]):p[q]+=v*(k[i+d+1]-x0)/w;p[q+1]-=v/w
                M[i]=p
            N=M
        out.append(N)
    return out
class Data:pass
def load(fn):
    o=json.load(open(fn));D=Data();q=o['scale'];D.lam=Fr(o['lam']);D.K=D.lam**-2-D.lam**2;assert 0<D.lam<1 and q==2**24
    K=[[Fr(a,64) for a in o[k]] for k in('kt64','kh64','ke64')];D.kt,D.kh,D.ke=K
    for k in K:assert k==sorted(set(k)) and 0 in k[1:-1]
    assert all(a==-b for a,b in zip(D.kh,D.kh[::-1]))
    z=[k.index(0) for k in K];D.z=z;P=[bpoly(k) for k in K];D.beta=Fr(o['beta'],q);nt,nh,ne=[len(k) for k in K];C={}
    for k,s in FN.items():
        c=np.array(o['f'][k],dtype=np.int64);assert abs(c).max()<2**52
        if c.shape[2]>1:c=np.concatenate([c,c[:,:,-1:]+(o['kappa'] if k=='W' else 0)],2);assert c.shape==(nt+2,nh+2,ne+2)
        else:assert c.shape==(nt+2,nh+2,1);c=np.repeat(c,ne+2,2)
        assert (c==s*c[:,::-1]).all() and (c[0]==c[1]).all() and (c[-1]==c[-2]).all() and (c[:,0]==c[:,1]).all()   # parity, zero normal slopes
        C[k]=c
    assert (C['p']>=0).all()
    assert D.beta==0 and D.ke[0]<=-D.lam and len(o['f']['p'][0][0])==1 and len(o['f']['B'][0][0])==1   # as in the paper
    def at0(k,d):                                                                 # exact derivative at the origin
        s=Fr(0);f=lambda n:[1,1,2,6][n];w=[P[a][z[a]] for a in range(3)]
        for i,a in w[0].items():
            if not a[d[0]]:continue
            for j,b in w[1].items():
                if not b[d[1]]:continue
                for m,c in w[2].items():
                    if c[d[2]]:s+=int(C[k][i,j,m])*a[d[0]]*b[d[1]]*c[d[2]]
        return s*f(d[0])*f(d[1])*f(d[2])/q
    # exact normalisation at the origin by subtracting constants (and a multiple of e from W)
    D.c0={k:Fr(0) for k in FN};D.c1=at0('W',(0,0,1))
    for k in('pi','A','W'):D.c0[k]=at0(k,(0,0,0))
    D.c0['G2']=at0('G2',(0,0,0))-(at0('X',(0,1,0))-at0('W',(1,0,0)))/2
    D.gamma=2*D.K-at0('W',(1,0,0))
    for a in(z[0]-1,z[0]):                                                        # p=0 next to L=0
        for i in P[0][a]:
            for j in P[1][z[1]]:assert (C['p'][i,j]==0).all()
    B=[np.zeros((len(p),n+2,4)) for p,n in zip(P,(nt,nh,ne))]
    for a in range(3):
        for c,N in enumerate(P[a]):
            for i,v in N.items():B[a][c,i]=[float(u) for u in v]
    B[1]=B[1][z[1]:]
    D.C={};D.eC={}
    for k in FN:
        c=C[k]/q;D.C[k]=np.einsum('ijk,aim,bjn,clo->abcmno'.replace('l','k'),c,*B,optimize=True)
        D.eC[k]=np.einsum('ijk,aim,bjn,cko->abcmno',abs(c),*[abs(b) for b in B],optimize=True)*1e-13
    D.elo=-float(D.lam)*(1+1e-15);assert abs(D.elo-float(D.ke[0]))<.02   # only e>-lambda occurs; the first e-cell polynomial is used on [-lambda,.]
    D.ft,D.fh,D.fe=[np.array([float(a) for a in k]) for k in(D.kt,D.kh[z[1]:],D.ke)];return D
class T:
    """c + g0 u0 + g1 u1 + g2 u2 + [-r,r],  |u_i|<=1"""
    __slots__=('c','g','r')
    def __init__(s,c,g=None,r=0.):
        s.c=np.asarray(c,float);s.g=np.zeros((3,)+s.c.shape) if g is None else g;s.r=np.broadcast_to(np.asarray(r,float),s.c.shape)
    def __add__(s,o):
        o=tm(o);c=s.c+o.c;g=(s.g.reshape(3,-1) if s.c.ndim==0 else s.g)+(o.g.reshape(3,-1) if o.c.ndim==0 else o.g)
        if c.ndim==0:g=g.reshape(3)
        return T(c,g,(s.r+o.r+E*(abs(c)+abs(g).sum(0)))*UP)
    __radd__=__add__
    def __neg__(s):return T(-s.c,-s.g,s.r)
    def __sub__(s,o):return s+(-tm(o))
    def __rsub__(s,o):return tm(o)+(-s)
    def __mul__(s,o):
        o=tm(o);a=s.g.reshape(3,-1) if s.c.ndim==0 else s.g;b=o.g.reshape(3,-1) if o.c.ndim==0 else o.g
        c=s.c*o.c;g=s.c*b+a*o.c;n1,n2=abs(a).sum(0),abs(b).sum(0)
        r=abs(s.c)*o.r+abs(o.c)*s.r+(n1+s.r)*(n2+o.r)+4*E*(abs(s.c)+n1)*(abs(o.c)+n2)
        if c.ndim==0:g=g.reshape(3);r=np.asarray(r).reshape(())
        return T(c,g,r*UP)
    __rmul__=__mul__
def tm(x):
    if isinstance(x,T):return x
    if isinstance(x,Fr):f=float(x);return T(f,None,abs(f)*E)
    return T(x)
BI=np.array([[1,1,1,1],[0,1,2,3],[0,0,1,3],[0,0,0,1]],float)
class Fun:
    """Taylor data of all functions on a batch of boxes (cell indices i, local centres u, half widths r; arrays (3,N))"""
    def __init__(s,D,i,u,r,ec):
        s.D,s.i,s.r,s.ec=D,i,r,ec;s.N=i.shape[1];s.cache={};s.S=[]
        for a in range(3):
            M=np.zeros((s.N,4,4))
            for p in range(4):
                for m in range(p,4):M[:,p,m]=BI[p,m]*u[a]**(m-p)
            s.S.append(M)
        s.R=np.stack([r**p for p in range(4)],2)   # (3,N,4)
    def tay(s,k):
        if k not in s.cache:
            i=s.i;c=s.D.C[k][i[0],i[1],i[2]];e=s.D.eC[k][i[0],i[1],i[2]]
            def sh(c,S):
                n=s.N;c=np.matmul(S[0],c.reshape(n,4,16)).reshape(n,4,4,4)
                c=np.matmul(S[1][:,None],c);return np.matmul(c,S[2].transpose(0,2,1)[:,None])
            v=sh(c,s.S);e=sh(e+4e-14*abs(c),[abs(q) for q in s.S])
            if s.D.c0[k]:q=float(s.D.c0[k]);v[:,0,0,0]-=q;e[:,0,0,0]+=1e-14*(abs(q)+abs(v[:,0,0,0]))
            if k=='W':q=float(s.D.c1);v[:,0,0,0]-=q*s.ec;v[:,0,0,1]-=q;e[:,0,0,0]+=1e-14*abs(q)*(1+abs(s.ec))+1e-14*abs(v[:,0,0,0]);e[:,0,0,1]+=1e-14*(abs(q)+abs(v[:,0,0,1]))
            s.cache[k]=(v,e)
        return s.cache[k]
    def __call__(s,k,a=0,b=0,c=0):
        v,e=s.tay(k);f=[np.array([np.prod([i+z for z in range(1,p+1)]) if p else 1. for i in range(4-p)]) for p in(a,b,c)]
        w=np.einsum('i,j,k->ijk',*f)[None]*s.R[0][:,:4-a,None,None]*s.R[1][:,None,:4-b,None]*s.R[2][:,None,None,:4-c]
        x=v[:,a:,b:,c:]*w;err=(e[:,a:,b:,c:]*w).sum((1,2,3));z=np.zeros(s.N);A=abs(x);tot=A.sum((1,2,3))
        g=np.stack([x[:,1,0,0] if a<3 else z,x[:,0,1,0] if b<3 else z,x[:,0,0,1] if c<3 else z])
        r=np.maximum(tot-abs(x[:,0,0,0])-abs(g).sum(0),0)+err+3e-14*tot;return T(x[:,0,0,0],g,r*UP)
def ax(v,r,a):   # the coordinate itself: v + r u_a
    g=np.zeros((3,len(v)));g[a]=r;return T(np.array(v),g,1e-15*(abs(v)+r))
def expt(t,r):e=np.exp(t);g=np.zeros((3,len(t)));g[0]=e*r;return T(e,g,e*np.exp(r)*r*r/2*UP+1e-14*e)
def cs(h,r):
    c,s=np.cos(h),np.sin(h);R=r*r/2*UP+1e-14;g=np.zeros((3,len(h)));f=g.copy();g[1]=-s*r;f[1]=c*r;return T(c,g,R),T(s,f,R)
def matrix(D,F,e,TT,x,y,s,ft,fh,ct):
    """entries (i<=j) of the symmetric 7x7 matrix; z0 is rescaled by s (s=e^-tau at tau>=tau_+, else 1); ct=cos(theta).
    Multiplier term p*(|v|^2-cos(theta)^2) (Schwarz-Pick, valid because Re F'>0) instead of the Koebe term p*(|v-i|^2-4)"""
    l,il,K,ga,be=tm(D.lam),tm(1/D.lam),tm(D.K),tm(D.gamma),tm(D.beta);z=0.;s2=s*s
    f=lambda k,a=0,b=0,c=0:F(k,a,b,c) if (a==0 or ft) and (b==0 or fh) else tm(0.)
    pi,A,B,W,p=f('pi'),f('A'),f('B'),f('W'),f('p');Ae,We,Be=f('A',0,0,1),f('W',0,0,1),f('B',0,0,1);G1e,G2e=f('G1',0,0,1),f('G2',0,0,1)
    At,Ah,Bt,Bh=f('A',1),f('A',0,1),f('B',1),f('B',0,1);H=lambda q:q*.5;Q={}
    Q[0,0]=(pi-K)*(TT-s2)+s2*(W-e*We-ct*ct*p)+ga*(s*x-s2)
    Q[0,1]=H(s*(f('W',0,1)+f('X',1)-2.*f('G1')+e*G1e));Q[0,2]=H(s*(f('X',0,1)-f('W',1)-2.*f('G2')+e*G2e))
    Q[0,3]=H(s*(e*Ae-l*pi-A));Q[0,5]=H(be*y+s*(f('X',0,0,1)-B+e*Be));Q[0,6]=H(be*(x-s)+s*(We-il*pi))
    Q[1,3]=H(-Ah);Q[1,4]=Q[2,3]=H(At);Q[2,4]=H(Ah);Q[1,5]=H(G2e-Bh);Q[2,6]=H(Bh-G2e);Q[1,6]=Q[2,5]=H(Bt-G1e)
    q=H(pi+Ae);Q[3,6]=-q;Q[4,5]=q;Q[1,1]=Q[2,2]=p-f('G1',0,1)+f('G2',1)
    for i in range(3,7):Q[i,i]=tm(1.)
    return Q
SG=[(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
def lower(Q,n,N,sc=None):
    M=np.zeros((4,N,n,n));R=np.zeros((N,n,n))
    for (i,j),q in Q.items():
        q=tm(q)
        for l,v in enumerate((q.c,)+tuple(q.g)):M[l][:,i,j]=v;M[l][:,j,i]=v
        R[:,i,j]=q.r;R[:,j,i]=q.r
    if sc is not None:S=sc[:,:,None]*sc[:,None,:];M*=S;R=R*S*UP+abs(M).sum(0)*4e-15
    rad=R.sum(2).max(1)*UP;tol=2e-12*(1+abs(M).sum((0,2,3)))
    e=np.linalg.eigvalsh(M[0])[:,0]-tol-rad;v=abs(M[1:]).sum(3).max(2).sum(0)*UP
    lo=e-v;m=np.where((lo<=0)&(e>0))[0]        # centre positive but crude bound fails: use the 8 corners (affine part)
    if len(m):
        b=np.full(len(m),np.inf)
        for s in SG:b=np.minimum(b,np.linalg.eigvalsh(M[0][m]+s[0]*M[1][m]+s[1]*M[2][m]+s[2]*M[3][m])[:,0])
        lo[m]=b-tol[m]-rad[m]
    return lo
D=None;R0=2.**-14;HM=101/64   # > pi/2: only |theta|<=pi/2 occurs when Re F'>=0
def init(fn):
    global D;D=load(fn)
# box arrays: columns i0,i1,i2, u0,u1,u2 (local centre or, for s/phi axes, the coordinate), r0,r1,r2
def test(a):
    kind,B=a;n=len(B);i=B[:,:3].astype(int).T;u=B[:,3:6].T.copy();r=B[:,6:9].T.copy();Z=np.zeros(n);one=tm(np.ones(n))
    ec=D.fe[i[2]]+u[2];e=ax(ec,r[2],2)
    if kind=='interior':
        t,h=D.ft[i[0]]+u[0],D.fh[i[1]]+u[1];F=Fun(D,i,u,r,ec);g=expt(t,r[0]);c,s=cs(h,r[1]);Q=matrix(D,F,e,g*g,g*c,g*s,one,1,1,c)
        sc=np.ones((n,7));sc[:,0]=1/np.sqrt(np.maximum(np.minimum(1,t*t+h*h+ec*ec)*(1+np.exp(2*t)),1e-14));L=lower(Q,7,n,sc)
        L[(abs(t)+r[0]<=R0)&(h+r[1]<=R0)&(abs(ec)+r[2]<=R0)]=1.;return L
    if kind in('left','leftcorner'):
        i[0]=0;u[0]=0;r[0]=0;fh=kind=='left'
        if not fh:i[1]=len(D.fh)-2;u[1]=D.fh[-1]-D.fh[-2];r[1]=0
        ch,_=cs(D.fh[i[1]]+u[1],r[1]);F=Fun(D,i,u,r,ec);E0=np.exp(D.ft[0])*(1+1e-14);L=np.full(n,np.inf)
        for TT in(0.,E0*E0*UP):
            for x in(E0,-E0):
                for y in(E0,-E0):L=np.minimum(L,lower(matrix(D,F,e,T(Z+TT),T(Z+x),T(Z+y),one,0,fh,ch),7,n))
        return L
    if kind in('right','rightcorner'):
        s=ax(u[0],r[0],0);fh=kind=='right';phi=(D.fh[i[1]]+u[1]) if fh else u[1].copy();c,y=cs(phi,r[1])
        i[0]=len(D.ft)-2;u[0]=D.ft[-1]-D.ft[-2];r[0]=0
        if not fh:i[1]=len(D.fh)-2;u[1]=D.fh[-1]-D.fh[-2];r[1]=0
        return lower(matrix(D,Fun(D,i,u,r,ec),e,one,c,y,s,0,fh,c),7,n)
    if kind=='side':
        g=expt(D.ft[i[0]]+u[0],r[0]);c,y=cs(u[1],r[1]);i[1]=len(D.fh)-2;u[1]=D.fh[-1]-D.fh[-2];r[1]=0
        return lower(matrix(D,Fun(D,i,u,r,ec),e,g*g,g*c,g*y,one,1,0,None),7,n)
def split(B):
    k=B[:,6:9].argmax(1);out=[];a=np.arange(len(B))
    for s in(1,-1):C=B.copy();C[a,6+k]/=2;C[a,3+k]+=s*C[a,6+k];out.append(C)
    return np.concatenate(out)
def adapt(P,kind,B,maxn=300000000,tmax=float(os.environ.get('TMAX','1e9'))):
    n=0;t0=time.time();lo=np.inf
    while len(B):
        L=np.concatenate(P.map(test,[(kind,B[s:s+2000]) for s in range(0,len(B),2000)],chunksize=1));ok=L>0
        if ok.any():lo=min(lo,L[ok].min())
        n+=len(B);bad=~ok
        if len(B)>200000:print('   ',kind,'level boxes',len(B),'remaining',int(bad.sum()),'%.0fs'%(time.time()-t0),flush=True)
        if bad.any() and (B[bad][:,6:9].max(1).min()<1e-6 or n>maxn or time.time()-t0>tmax):
            b=B[bad];k=b[:,6:9].max(1).argmin();i=b[k,:3].astype(int);print(kind,'FAILED after',n,'boxes, left',bad.sum(),'e.g. centre',D.ft[i[0]]+b[k,3],D.fh[i[1]]+b[k,4],D.fe[i[2]]+b[k,5],'width',b[k,6:9]);return False
        B=split(B[bad]) if bad.any() else B[:0]
    print(f'{kind}: ok, {n} boxes, {time.time()-t0:.1f}s',flush=True);return True
def origin():
    ok=True
    for st in(1,-1):
        for se in(1,-1):
            z=D.z;i=np.array([[z[0] if st>0 else z[0]-1],[0],[z[2] if se>0 else z[2]-1]]);h=R0/2;r=np.full((3,1),h);w=[D.ft[i[0,0]+1]-D.ft[i[0,0]],0,D.fe[i[2,0]+1]-D.fe[i[2,0]]]
            assert min(w[0],w[2],D.fh[1])>=R0
            u=np.array([[h if st>0 else w[0]-h],[h],[h if se>0 else w[2]-h]]);tc,ec=np.array([st*h]),np.array([se*h]);F=Fun(D,i,u,r,ec)
            e=ax(ec,r[2],2);g=expt(tc,r[0]);c,s=cs(np.array([h]),r[1]);x,y,TT=g*c,g*s,g*g;U=TT-1.;l,il,K,ga,be=tm(D.lam),tm(1/D.lam),tm(D.K),tm(D.gamma),tm(D.beta);Q={}
            def d(k,a,b=None):   # derivative along multi-index list
                m=[0,0,0]
                for q in a:m[q]+=1
                return F(k,*m)
            Pi=lambda *a:d('pi',a);W=lambda *a:d('W',a)
            for a in range(3):
                for b in range(a,3):
                    H=Pi(a,b)*U+W(a,b)-e*W(a,b,2)
                    if a==0:H=H+2.*(Pi(b)*TT)
                    if b==0:H=H+2.*(Pi(a)*TT)+4.*((Pi()-K)*TT)
                    if b==2:H=H-W(a,2)
                    if a==2:H=H-W(b,2)
                    if (a,b)==(0,0):H=H+ga*x
                    if (a,b)==(0,1):H=H-ga*y
                    if (a,b)==(1,1):H=H-ga*x
                    Q[a,b]=H*.5
            for a in range(3):
                X=lambda *q:d('X',q);G1=lambda *q:d('G1',q);G2=lambda *q:d('G2',q);A=lambda *q:d('A',q);B=lambda *q:d('B',q)
                q1=W(1,a)+X(0,a)-2.*G1(a)+e*G1(2,a);q2=X(1,a)-W(0,a)-2.*G2(a)+e*G2(2,a);q3=e*A(2,a)-l*Pi(a)-A(a)
                q5=X(2,a)-B(a)+e*B(2,a)+(be*y if a==0 else be*x if a==1 else tm(0.));q6=W(2,a)-il*Pi(a)+(be*x if a==0 else -(be*y) if a==1 else tm(0.))
                if a==2:q1=q1+G1(2);q2=q2+G2(2);q3=q3+A(2);q5=q5+B(2)
                for j,q in((3,q1),(4,q2),(5,q3),(7,q5),(8,q6)):Q[a,j]=q*.5
            M=matrix(D,F,e,TT,x,y,tm(np.ones(1)),1,1,c)
            for (a,b),q in M.items():
                if a>0:Q[a+2,b+2]=q
            Q={k:T(q.c+0*tc,None,(abs(q.g.reshape(3,-1)).sum(0)+q.r)*UP) for k,q in((k,tm(q)) for k,q in Q.items())}
            L=lower(Q,9,1)[0];print('origin box tau%s0 e%s0: %.4f'%('><'[st<0],'><'[se<0],L));ok&=bool(L>0)
    return ok
def main(fn,np_=4):
    init(fn);print('class Re F\'>=0 (|theta|<=pi/2), |y F\'\'/F\'|<=cos(theta) used; lambda =',D.lam,' K =',D.K,' beta ~ %.5f gamma ~ %.5f'%(D.beta,D.gamma),flush=True);t0=time.time()
    assert HM>np.pi/2+1e-3
    nt,ne=len(D.ft)-1,len(D.fe)-1;wt,we=[np.diff(k)/2 for k in(D.ft,D.fe)];s1=np.exp(-D.ft[-1])*(1+1e-13)/2;ok=origin()
    hs=[(j,(min(D.fh[j+1],HM)-D.fh[j])/2) for j in range(len(D.fh)-1) if D.fh[j]<HM]      # theta cells cut at HM (dyadic, exact)
    assert D.fh[0]==0 and D.fh[hs[-1][0]+1]>=HM
    lo=D.elo-D.fe[0];first=((D.fe[1]-D.fe[0]+lo)/2,(D.fe[1]-D.fe[0]-lo)/2*UP);X=lambda i,j,k,a,b,c:[i,j,k,a[0],b[0],c[0],a[1],b[1],c[1]] if k else [i,j,k,a[0],b[0],first[0],a[1],b[1],first[1]]
    q=lambda w:(w,w);z=(0.,0.)
    with Pool(np_,init,(fn,)) as P:
        A=lambda kind,B:adapt(P,kind,np.array(B,float))
        ok&=A('left',[X(0,j,k,z,q(w),q(we[k])) for j,w in hs for k in range(ne)])
        ok&=A('right',[X(0,j,k,q(s1),q(w),q(we[k])) for j,w in hs for k in range(ne)])
        ok&=A('interior',[X(i,j,k,q(wt[i]),q(w),q(we[k])) for i in range(nt) for j,w in hs for k in range(ne)])
    print(('VERIFIED (class without overhang): stable for lambda >= %s, strain %.4g%%'%(D.lam,100*float(1-D.lam)) if ok else 'NOT VERIFIED')+'  (%.0fs)'%(time.time()-t0));return ok
if __name__=='__main__':sys.exit(0 if main(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 4) else 1)
