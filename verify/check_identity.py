# second-order check of  2dE = int|grad eta|^2 - (lam^-2-lam^2) int|F'-1|^2  against the direct second variation
import numpy as np
from scipy.integrate import quad
def E1(lam,k,q,q1,q2):
    f=lambda y:lam**2*(q1(y)**2+q2(y)**2/k**2)+lam**-2*(k*k*q(y)**2+q1(y)**2)
    return quad(f,-60,0,limit=400)[0]+2*lam**-2*q(0)*q1(0)          # times a^2/2 per unit X1
def E2(lam,k,q,q1,q2):
    kp=k/lam; K=lam**-2-lam**2
    # zeta2=z, y=lam*z ; eta1=sin*(G/lam^2 + q'(y)/k), eta2=cos*(G-q(y)), G=e^{kp z}
    def f(z):
        y=lam*z;G=np.exp(kp*z)
        e1=G/lam**2+q1(y)/k; e1z=kp*G/lam**2+lam*q2(y)/k; e2=G-q(y); e2z=kp*G-lam*q1(y)
        return kp**2*(e1**2+e2**2)+e1z**2+e2z**2
    # F~ = (a/lam)(sin,cos)G : |h|^2=|grad F2|^2=(a/lam)^2 kp^2 G^2, i.e. 2x in units of a^2/2
    return lam*(quad(f,-60,0,limit=400)[0]-2*K*kp**2/lam**2*quad(lambda z:np.exp(2*kp*z),-60,0)[0])
for lam,k,al,m1,m2 in ((.7,1,1.6,1,3),(.5,1,1.3,1.,4.),(.9,2,.3,1.5,5),(.52,1,1.37,1,1/.52**2)):
    q=lambda y:al*np.exp(m1*y)+(1-al)*np.exp(m2*y);q1=lambda y:al*m1*np.exp(m1*y)+(1-al)*m2*np.exp(m2*y);q2=lambda y:al*m1**2*np.exp(m1*y)+(1-al)*m2**2*np.exp(m2*y)
    print(lam,E1(lam,k,q,q1,q2),E2(lam,k,q,q1,q2))
