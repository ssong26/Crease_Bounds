# Data files for the numerical statements

Notation is that of `crease_bounds.tex`. The files contain only coefficients. No program of ours is included.

## 1. `certificate_076.json`, `certificate_069_no_overhang.json` (Theorem 9, Proposition 11)

Fields:
- `lam`: the stretch lambda, as a fraction.
- `kt64`, `kh64`, `ke64`: the nodes in tau, theta and e. Divide by 64. Lengths 14, 15, 4.
- `scale` = 2^24. All coefficients, and `kappa`, are integers to be divided by `scale`.
- `f`: the coefficient arrays. `beta` is 0 and is not used.

Names in the file and in the paper:

| file | `pi` | `W` | `X` | `A` | `B` | `G1` | `G2` | `p` |
|---|---|---|---|---|---|---|---|---|
| paper | q | W | Z | S_1 | S_2 | G_1 | G_2 | p |

**Splines.** Each function is a tensor product of cubic B-splines on clamped knots: every interior node is a simple knot, both end nodes have multiplicity 4. The standard normalization is used (the B-splines sum to 1). For n nodes there are n+2 basis functions, so the full array has shape 16 x 17 x 6, with index order (tau, theta, e).

**The e-direction.** The arrays have only 5 entries in the third index. The sixth is
- equal to the fifth, for `pi`, `X`, `A`, `G1`, `G2`;
- equal to the fifth plus `kappa`, for `W`.

`B` and `p` have one entry in the third index and do not depend on e.

**Normalization at the origin.** Let a tilde denote the splines read from the file, and let all values and derivatives below be taken at (tau, theta, e) = (0,0,0). The functions of the paper are

    q   = q~   - q~(0)
    S_1 = S_1~ - S_1~(0)
    W   = W~   - W~(0) - e * (dW~/de)(0)
    G_2 = G_2~ - G_2~(0) + ( (dZ~/dtheta)(0) - (dW~/dtau)(0) ) / 2
    gamma = 2K - (dW~/dtau)(0),   K = lambda^-2 - lambda^2

Z, S_2, G_1 and p are used as they are.

**Outside the box.** tau in [-3, 51/32], |theta| <= 4, e <= 3: outside, each function takes its value at the nearest point of the box, except that for e > 3 the function W continues linearly in e with its slope at e = 3. This slope is one number for all (tau, theta).

**What has to be verified.** Q >= 0 in (Qform) for all real v_1, v_2, m_11, m_12, m_21, m_22, for all (tau, theta) and e > -lambda. For the file `069` the term with p in (Qform) is p (|v|^2 - cos^2 theta), and only |theta| < pi/2 is needed. The 7 x 7 matrix degenerates at the origin (tau, theta, e) = 0; see part (2) in the proof of Theorem 9.

## 2. `crease_map.npz` = `crease_map.json` (Proposition 12, properties (a)-(f))

Both files hold the same numbers. All numbers are IEEE doubles and are to be taken as exact.
- `sk`: 37 nodes in s = ln R, from -4 to 7. `tk`: 11 nodes in y = 2 Theta / pi, from 0 to 1.
- `c1`, `c2`: 74 x 22 coefficients of U and W, index order (s, y).
- `h`: the tip is at (0, -h).

**Splines.** U and W are tensor products of cubic B-splines, where every interior node is a DOUBLE knot and both end nodes have multiplicity 4. So the functions are C^1.

Note the different scaling in (crease): psi_1 = R (sin Theta + U), but psi_2 = -R cos Theta + W.

**Two adjustments of c2 (indices from 0).**
1. The area coefficient k is `c2[36, 21]`. Replace it by the root of the area condition, int_Q (J - 1) dX = 0. The integral is affine in k. The root differs from the stored value by about 8e-6. Include the region s < -4.
2. After that, the row `c2[1, :]` is defined by `c2[1,j] = c2[0,j] + (c2[0,j] + h) * (sk[1] - sk[0]) / 3`. This is the C^1 matching at s = -4.

**Outside the grid.** For s <= -4: U(s, Theta) = U(-4, Theta) and W(s, Theta) + h = e^(s+4) (W(-4, Theta) + h). For s >= 7: U = W = 0.

**What has to be verified.** Properties (a)-(f) in Section 4.1, and A, B in Proposition 12 for the corrected map psi* = psi o M^-1, with integrals over the half Q. The formulas are (M) and (energy).
