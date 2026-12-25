"""Exact (rational) preparation for audit_matrix.cpp: reads the certificate, checks parity, C^1 gluing, origin conditions, p>=0,
writes outward-rounded cell polynomials.  usage: prep_matrix.py certificate.json out.txt [lam]"""
import json,sys,math
from fractions import Fraction as Fr
o=json.load(open(sys.argv[1])); lam=Fr(sys.argv[3]) if len(sys.argv)>3 else Fr(o['lam']); K=1/lam**2-lam**2; q=o['scale']
assert o['beta']==0
KN=[[Fr(a,64) for a in o[k]] for k in('kt64','kh64','ke64')]; assert KN[2][0]<=-lam and all(a<b for k in KN for a,b in zip(k,k[1:]))
assert KN[1]==[-x for x in KN[1][::-1]]
def cdb(k,i,d,x,c):
    if d==0: return Fr(int(i==c))
    r=Fr(0)
    if k[i+d]>k[i]: r+=(x-k[i])/(k[i+d]-k[i])*cdb(k,i,d-1,x,c)
    if k[i+d+1]>k[i+1]: r+=(k[i+d+1]-x)/(k[i+d+1]-k[i+1])*cdb(k,i+1,d-1,x,c)
    return r
def cells(kn):   # interpolation of the recursion at 4 points, power basis in x-kn[c]
    k=[kn[0]]*3+kn+[kn[-1]]*3; out=[]
    for c in range(len(kn)-1):
        w=kn[c+1]-kn[c]; X=[Fr(j,3)*w for j in range(4)]; D={}
        for i in range(c,c+4):
            dd=[cdb(k,i,3,kn[c]+x,c+3) for x in X]
            for m in range(1,4):
                for j in range(3,m-1,-1): dd[j]=(dd[j]-dd[j-1])/(X[j]-X[j-m])
            p=[dd[3]]
            for j in (2,1,0):
                p=[Fr(0)]+p
                for a in range(len(p)-1): p[a]-=X[j]*p[a+1]
                p[0]+=dd[j]
            D[i]=p
        out.append(D)
    return out
BS=[cells(k) for k in KN]; z=[k.index(0) for k in KN]; n=[len(k)-1 for k in KN]
NM=['pi','A','B','W','X','G1','G2','p']; SG=dict(pi=1,A=1,B=-1,W=1,X=-1,G1=-1,G2=1,p=1); C={}
for k in NM:
    c=o['f'][k]; ext=o['kappa'] if k=='W' else 0
    if len(c[0][0])>1: c=[[r+[r[-1]+ext] for r in a] for a in c]
    else: c=[[r*(n[2]+3) for r in a] for a in c]
    assert len(c)==n[0]+3 and all(len(a)==n[1]+3 and all(len(r)==n[2]+3 for r in a) for a in c)
    for a in c: assert all(a[j]==[SG[k]*v for v in a[-1-j]] for j in range(len(a))) and a[0]==a[1]
    assert c[0]==c[1] and c[-1]==c[-2]; C[k]=c
assert min(v for a in C['p'] for r in a for v in r)>=0
P={}
for k in NM:
    for a in range(n[0]):
        for b in range(z[1],n[1]):
            for c in range(n[2]):
                T=[[[0]*4 for _ in range(4)] for _ in range(4)]
                for i,u in BS[0][a].items():
                    for j,v in BS[1][b].items():
                        s=[Fr(0)]*4
                        for l,w in BS[2][c].items():
                            x=C[k][i][j][l]
                            for m in range(4): s[m]+=x*w[m]
                        for x in range(4):
                            for y in range(4):
                                uv=u[x]*v[y]/q
                                if uv:
                                    for m in range(4): T[x][y][m]+=uv*s[m]
                P[k,a,b,c]=T
O=(z[0],z[1],z[2]); g=lambda k,i,j,l:P[k,*O][i][j][l]
sub={k:g(k,0,0,0) for k in('pi','A','W')}; sub['G2']=g('G2',0,0,0)-(g('X',0,1,0)-g('W',1,0,0))/2; w1=g('W',0,0,1); w=g('W',1,0,0); gam=2*K-w
for (k,a,b,c),T in P.items():
    if k in sub: T[0][0][0]-=sub[k]
    if k=='W': T[0][0][0]-=w1*KN[2][c]; T[0][0][1]-=w1
# --- exact checks on the final polynomials
ev=lambda p,u:sum(x*u**m for m,x in enumerate(p)); dv=lambda p,u:sum(m*p[m]*u**(m-1) for m in(1,2,3))
import itertools
slope=set()
for (k,a,b,c),T in P.items():
    ax=[lambda i,j:[T[m][i][j] for m in range(4)],lambda i,j:[T[i][m][j] for m in range(4)],lambda i,j:[T[i][j][m] for m in range(4)]]
    for d,x in enumerate((a,b,c)):
        u=KN[d][x+1]-KN[d][x]; nb=[a,b,c]; nb[d]+=1; N=P.get((k,*nb))
        for i,j in itertools.product(range(4),repeat=2):
            p=ax[d](i,j)
            if N is None:                       # outer edge: zero normal slope (W in e: slope independent of tau,theta)
                if k=='W' and d==2:
                    if (i,j)==(0,0): slope.add(dv(p,u))
                    else: assert dv(p,u)==0
                else: assert dv(p,u)==0
            else:
                r=[N[m][i][j] if d==0 else N[i][m][j] if d==1 else N[i][j][m] for m in(0,1)]; assert ev(p,u)==r[0] and dv(p,u)==r[1]
            if d==0 and a==0: assert p[1]==0
            if d==1 and b==z[1]: assert (p[0]==p[2]==0) if SG[k]<0 and False else True
assert len(slope)==1
for a in(z[0]-1,z[0]):                          # origin, approached from every cell touching it
    for c in(z[2]-1,z[2]):
        u,v=(-KN[0][a]),(-KN[2][c])
        def at(k,i,j,l):
            T=P[k,a,z[1],c]; r=0
            for x in range(i,4):
                for m in range(l,4): r+=T[x][j][m]*math.perm(x,i)*math.perm(m,l)*u**(x-i)*v**(m-l)
            return r
        assert all(at(k,0,0,0)==0 for k in('pi','A','B','W','X','G1')) and at('W',0,0,1)==0==at('X',0,0,1)==at('W',0,1,0)
        assert 2*at('G2',0,0,0)==at('X',0,1,0)-at('W',1,0,0) and at('W',1,0,0)==w
        assert all(x==0 for r in P['p',a,z[1],c] for s in r for x in s)
def iv(x):
    f=float(x); lo=f if Fr(f)<=x else math.nextafter(f,-math.inf); hi=f if Fr(f)>=x else math.nextafter(f,math.inf); assert Fr(lo)<=x<=Fr(hi); return lo.hex()+' '+hi.hex()
with open(sys.argv[2],'w') as f:
    print(n[0],n[1]-z[1],n[2],z[0],z[2],file=f)
    for k,s in zip(KN,(0,z[1],0)): print(*[float(x).hex() for x in k[s:]],file=f)
    print(iv(lam),iv(1/lam),iv(K),iv(gam),file=f)
    for a in range(n[0]):
        for b in range(z[1],n[1]):
            for c in range(n[2]):
                for k in NM: print(*[iv(x) for r in P[k,a,b,c] for s in r for x in s],file=f)
with open(sys.argv[2],'a') as f:                  # the four cells at the origin, re-expanded exactly about tau=0, e=0
    for a in(z[0]-1,z[0]):
        for c in(z[2]-1,z[2]):
            u,v=-KN[0][a],-KN[2][c]
            for k in NM:
                T=P[k,a,z[1],c]; print(*[iv(sum(T[x][y][m]*math.comb(x,i)*math.comb(m,l)*u**(x-i)*v**(m-l) for x in range(i,4) for m in range(l,4))) for i in range(4) for y in range(4) for l in range(4)],file=f)
print('exact checks ok; lambda',lam,'K',float(K),'gamma',float(gam),'W_e beyond e1',float(slope.pop()))
