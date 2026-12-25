"""Property (f) of Section 4.1: psi_2(1, pi/2) > -h, computed exactly in rational arithmetic from the coefficients.
usage: check_contact_direction.py [crease_map.npz]"""
import os, sys
import numpy as np
from fractions import Fraction as F
fn = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'crease_map.npz')
d = np.load(fn); sk, c2, h = d['sk'], d['c2'], F(float(d['h']))
i = int(np.where(sk == 0)[0][0])
# spline value at the double knot s = 0, last column (Theta = pi/2)
H0, H1 = F(float(sk[i])) - F(float(sk[i-1])), F(float(sk[i+1])) - F(float(sk[i]))
v = (F(float(c2[2*i, -1]))*H1 + F(float(c2[2*i+1, -1]))*H0)/(H0 + H1)
print('psi_2(1,pi/2) =', float(v), '  -h =', float(-h))
ok = v > -h
print('PROVED: psi_2(1,pi/2) > -h' if ok else 'not proved')
sys.exit(0 if ok else 1)
