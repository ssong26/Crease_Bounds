"""
Part 3B: Rigorous interval-arithmetic verification of Proposition 12
and properties (a)-(f) of the crease map in crease_map.npz.

Method:
- Self-contained outward-rounded interval arithmetic (iv.py) with Taylor-series
  exp/sin/cos (no reliance on libm rounding).
- Exact rational double-knot cubic B-spline-to-monomial conversion per cell.
- Iterated 1D/2D 2-point Gauss-Legendre quadrature with rigorous O(r^4)
  4th-derivative remainders computed via 1D degree-4 Taylor arithmetic (Taylor4):
    int_{c-r}^{c+r} f(x) dx in r*(f(c - r/sqrt(3)) + f(c + r/sqrt(3))) + (8/45)*r^5 * c4([c-r, c+r])
  where c4 = f^(4) / 24.
  And in 2D (zero mixed derivatives needed!):
    int_B g(s, y) ds dy in rs*ry * sum_{pm,pm} g(s_pm, y_pm) + 4*rs*ry * ((4/45)*rs^4*c4_s(B) + (4/45)*ry^4*c4_y(B)).
- Exact algebraic cancellation of sin^2(Th) + cos^2(Th) - 1 = 0 in both J-1 and
  the energy densities e1, e2.
"""

import time
from fractions import Fraction
from pathlib import Path
import numpy as np

from iv import (
    Iv, dn, up, frac_to_iv,
    HALF_PI_LO, HALF_PI_HI,
    iv_exp_scalar_or_array as iv_exp,
    iv_cos, iv_sin,
)


DATA_DIR = Path(__file__).resolve().parent.parent / "crease_numerics"
HALF_PI = Iv(HALF_PI_LO, HALF_PI_HI)
INV_HALF_PI = Iv(1.0) / HALF_PI
INV_SQRT3 = Iv(1.0) / Iv(3.0).sqrt()  # rigorous enclosure of 1 / sqrt(3)
FOUR_OVER_45 = frac_to_iv(Fraction(4, 45))
EIGHT_OVER_45 = frac_to_iv(Fraction(8, 45))


# --- 1D Degree-4 Taylor arithmetic: (c0, c1, c2, c3, c4) where c_k = f^(k) / k! ---

class T4:
    __slots__ = ("c",)

    def __init__(self, c0, c1, c2, c3, c4):
        self.c = (Iv.ensure(c0), Iv.ensure(c1), Iv.ensure(c2), Iv.ensure(c3), Iv.ensure(c4))

    @staticmethod
    def const(val: Iv):
        v = Iv.ensure(val)
        z = Iv(np.zeros_like(v.lo), np.zeros_like(v.hi))
        return T4(v, z, z, z, z)

    def __neg__(self):
        return T4(*(-x for x in self.c))

    def __add__(self, o):
        if isinstance(o, T4):
            return T4(*(a + b for a, b in zip(self.c, o.c)))
        return T4(self.c[0] + o, self.c[1], self.c[2], self.c[3], self.c[4])

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if isinstance(o, T4):
            return T4(*(a - b for a, b in zip(self.c, o.c)))
        return T4(self.c[0] - o, self.c[1], self.c[2], self.c[3], self.c[4])

    def __rsub__(self, o):
        if isinstance(o, T4):
            return o.__sub__(self)
        return T4(o - self.c[0], -self.c[1], -self.c[2], -self.c[3], -self.c[4])

    def __mul__(self, o):
        if isinstance(o, T4):
            a, b = self.c, o.c
            c0 = a[0] * b[0]
            c1 = a[0] * b[1] + a[1] * b[0]
            c2 = a[0] * b[2] + a[1] * b[1] + a[2] * b[0]
            c3 = a[0] * b[3] + a[1] * b[2] + a[2] * b[1] + a[3] * b[0]
            c4 = a[0] * b[4] + a[1] * b[3] + a[2] * b[2] + a[3] * b[1] + a[4] * b[0]
            return T4(c0, c1, c2, c3, c4)
        v = Iv.ensure(o)
        return T4(*(x * v for x in self.c))

    def __rmul__(self, o):
        return self.__mul__(o)

    def sqr(self):
        a = self.c
        return T4(
            a[0].sqr(),
            2.0 * a[0] * a[1],
            2.0 * a[0] * a[2] + a[1].sqr(),
            2.0 * (a[0] * a[3] + a[1] * a[2]),
            2.0 * (a[0] * a[4] + a[1] * a[3]) + a[2].sqr(),
        )

    def __truediv__(self, o):
        if isinstance(o, T4):
            a, b = self.c, o.c
            inv_b0 = Iv(1.0) / b[0]
            q0 = a[0] * inv_b0
            q1 = (a[1] - b[1] * q0) * inv_b0
            q2 = (a[2] - b[1] * q1 - b[2] * q0) * inv_b0
            q3 = (a[3] - b[1] * q2 - b[2] * q1 - b[3] * q0) * inv_b0
            q4 = (a[4] - b[1] * q3 - b[2] * q2 - b[3] * q1 - b[4] * q0) * inv_b0
            return T4(q0, q1, q2, q3, q4)
        inv_o = Iv(1.0) / Iv.ensure(o)
        return self * inv_o


def t4_exp_ax(x: Iv, a: float) -> T4:
    """1D Taylor4 of exp(a * x) with respect to x."""
    e = iv_exp(a * x)
    return T4(e, a * e, (a * a / 2.0) * e, (a ** 3 / 6.0) * e, (a ** 4 / 24.0) * e)


def t4_sin_cos_ay(y: Iv, a: Iv):
    """1D Taylor4 of sin(a*y) and cos(a*y) with respect to y."""
    ay = a * y
    s = iv_sin(ay)
    c = iv_cos(ay)
    a2 = a.sqr()
    a3 = a2 * a
    a4 = a2.sqr()
    ts = T4(s, a * c, -0.5 * a2 * s, -(a3 / 6.0) * c, (a4 / 24.0) * s)
    tc = T4(c, -a * s, -0.5 * a2 * c, (a3 / 6.0) * s, (a4 / 24.0) * c)
    return ts, tc


def t4_from_derivs(d0, d1, d2, d3, d4):
    """Build T4 from raw derivatives f, f', f'', f''', f''''."""
    return T4(d0, d1, d2 / 2.0, d3 / 6.0, d4 / 24.0)


# --- Exact rational double-knot cubic B-spline to monomial conversion ---

def _poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return res


def _poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] += ai * bj
    return res


def exact_double_knot_cell_matrices(nodes_frac):
    inner = []
    for v in nodes_frac[1:-1]:
        inner.extend([v, v])
    t = [nodes_frac[0]] * 4 + inner + [nodes_frac[-1]] * 4
    n_cells = len(nodes_frac) - 1
    mats = []
    for m in range(n_cells):
        idx = 2 * m + 3
        x0 = nodes_frac[m]
        dx = nodes_frac[m + 1] - x0
        d1 = t[idx + 1] - t[idx]
        b1_0 = [(t[idx + 1] - x0) / d1, -dx / d1]
        b1_1 = [(x0 - t[idx]) / d1, dx / d1]

        d2_0 = t[idx + 1] - t[idx - 1]
        d2_1 = t[idx + 2] - t[idx]
        w2_0 = [c / d2_0 for c in b1_0]
        w2_1 = [c / d2_1 for c in b1_1]
        b2_0 = _poly_mul([t[idx + 1] - x0, -dx], w2_0)
        b2_1 = _poly_add(_poly_mul([x0 - t[idx - 1], dx], w2_0),
                         _poly_mul([t[idx + 2] - x0, -dx], w2_1))
        b2_2 = _poly_mul([x0 - t[idx], dx], w2_1)

        d3_0 = t[idx + 1] - t[idx - 2]
        d3_1 = t[idx + 2] - t[idx - 1]
        d3_2 = t[idx + 3] - t[idx]
        w3_0 = [c / d3_0 for c in b2_0]
        w3_1 = [c / d3_1 for c in b2_1]
        w3_2 = [c / d3_2 for c in b2_2]

        b3_0 = _poly_mul([t[idx + 1] - x0, -dx], w3_0)
        b3_1 = _poly_add(_poly_mul([x0 - t[idx - 2], dx], w3_0),
                         _poly_mul([t[idx + 2] - x0, -dx], w3_1))
        b3_2 = _poly_add(_poly_mul([x0 - t[idx - 1], dx], w3_1),
                         _poly_mul([t[idx + 3] - x0, -dx], w3_2))
        b3_3 = _poly_mul([x0 - t[idx], dx], w3_2)

        polys = [b3_0, b3_1, b3_2, b3_3]
        mats.append([[polys[j][a] for j in range(4)] for a in range(4)])
    return mats


def iv_matmul_2d(C_lo, C_hi, Ts_lo, Ts_hi, Ty_lo, Ty_hi):
    res1_lo = np.zeros((4, 4), dtype=np.float64)
    res1_hi = np.zeros((4, 4), dtype=np.float64)
    for a1 in range(4):
        acc = Iv(np.zeros(4), np.zeros(4))
        for j in range(4):
            acc = acc + Iv(C_lo[:, j], C_hi[:, j]) * Iv(Ty_lo[a1, j], Ty_hi[a1, j])
        res1_lo[:, a1] = acc.lo
        res1_hi[:, a1] = acc.hi
    res2_lo = np.zeros((4, 4), dtype=np.float64)
    res2_hi = np.zeros((4, 4), dtype=np.float64)
    for a0 in range(4):
        acc = Iv(np.zeros(4), np.zeros(4))
        for i in range(4):
            acc = acc + Iv(res1_lo[i, :], res1_hi[i, :]) * Iv(Ts_lo[a0, i], Ts_hi[a0, i])
        res2_lo[a0, :] = acc.lo
        res2_hi[a0, :] = acc.hi
    return res2_lo, res2_hi


def eval_poly2_deriv_grid(P_lo, P_hi, u: Iv, v: Iv, da: int, db: int, scale: Iv):
    """Evaluate d^{da+db} P / (du^da dv^db) * scale on tensor grid u (ns,) x v (ny,)."""
    ns = u.lo.shape[0]
    ny = v.lo.shape[0]
    if da >= 4 or db >= 4:
        return Iv(np.zeros((ns, ny)), np.zeros((ns, ny)))
    fact = (1, 1, 2, 6)
    u_p = [Iv(np.ones(ns)), u, u.sqr(), u.sqr() * u]
    v_p = [Iv(np.ones(ny)), v, v.sqr(), v.sqr() * v]

    Cv_lo = np.zeros((4, ny), dtype=np.float64)
    Cv_hi = np.zeros((4, ny), dtype=np.float64)
    for a in range(da, 4):
        acc = Iv(np.zeros(ny), np.zeros(ny))
        for b in range(db, 4):
            fb = float(fact[b] // fact[b - db])
            acc = acc + (fb * Iv(P_lo[a, b], P_hi[a, b])) * v_p[b - db]
        Cv_lo[a] = acc.lo
        Cv_hi[a] = acc.hi

    out = Iv(np.zeros((ns, ny)), np.zeros((ns, ny)))
    for a in range(da, 4):
        fa = float(fact[a] // fact[a - da])
        up_a = Iv(u_p[a - da].lo[:, None], u_p[a - da].hi[:, None])
        cv_a = Iv(Cv_lo[a][None, :], Cv_hi[a][None, :])
        out = out + (fa * up_a) * cv_a
    return out * scale


def sum_iv_array(arr: Iv) -> Iv:
    lo = 0.0
    hi = 0.0
    for v in arr.lo.ravel():
        lo = float(dn(lo + v))
    for v in arr.hi.ravel():
        hi = float(up(hi + v))
    return Iv(lo, hi)


def gl2_nodes(edges):
    """Given 1D subcell edges (n+1,), return midpoints c, half-widths r (Iv), and GL2 nodes (x_m, x_p) as Iv."""
    a = edges[:-1]
    b = edges[1:]
    c = 0.5 * (a + b)
    r_lo = np.minimum(dn(b - c), dn(c - a))
    r_hi = np.maximum(up(b - c), up(c - a))
    # Exact subcell half-width interval [r_lo, r_hi], and box [a, b]
    r_iv = Iv(r_lo, r_hi)
    c_iv = Iv(c, c)
    dx = r_iv * INV_SQRT3
    xm = c_iv - dx
    xp = c_iv + dx
    box = Iv(a, b)
    return c_iv, r_iv, xm, xp, box


class RigorousCrease:
    def __init__(self, npz_path=None):
        if npz_path is None:
            npz_path = DATA_DIR / "crease_map.npz"
        d = np.load(npz_path)
        self.sk = d["sk"].astype(np.float64)
        self.tk = d["tk"].astype(np.float64)
        self.c1 = d["c1"].astype(np.float64).copy()
        self.c2_orig = d["c2"].astype(np.float64).copy()
        self.h_val = float(d["h"])
        self.h = Iv(self.h_val, self.h_val)

        self.ns_c = len(self.sk) - 1  # 36
        self.nt_c = len(self.tk) - 1  # 10

        self.sk_frac = [Fraction(float(x)) for x in self.sk]
        self.tk_frac = [Fraction(float(x)) for x in self.tk]

        Ts_frac = exact_double_knot_cell_matrices(self.sk_frac)
        Ty_frac = exact_double_knot_cell_matrices(self.tk_frac)

        def to_iv_mats(ms):
            lo = np.zeros((len(ms), 4, 4), dtype=np.float64)
            hi = np.zeros((len(ms), 4, 4), dtype=np.float64)
            for m, M in enumerate(ms):
                for a in range(4):
                    for j in range(4):
                        v = frac_to_iv(M[a][j])
                        lo[m, a, j], hi[m, a, j] = v.lo, v.hi
            return lo, hi

        self.Ts_lo, self.Ts_hi = to_iv_mats(Ts_frac)
        self.Ty_lo, self.Ty_hi = to_iv_mats(Ty_frac)

        self.ids_p = [[frac_to_iv((Fraction(1) / (self.sk_frac[m + 1] - self.sk_frac[m])) ** p) for p in range(5)] for m in range(self.ns_c)]
        self.idy_p = [[frac_to_iv((Fraction(1) / (self.tk_frac[m + 1] - self.tk_frac[m])) ** p) for p in range(5)] for m in range(self.nt_c)]

        self.P1_lo = np.zeros((self.ns_c, self.nt_c, 4, 4), dtype=np.float64)
        self.P1_hi = np.zeros((self.ns_c, self.nt_c, 4, 4), dtype=np.float64)
        for is_c in range(self.ns_c):
            for it in range(self.nt_c):
                blk = self.c1[2 * is_c:2 * is_c + 4, 2 * it:2 * it + 4]
                self.P1_lo[is_c, it], self.P1_hi[is_c, it] = iv_matmul_2d(
                    blk, blk, self.Ts_lo[is_c], self.Ts_hi[is_c], self.Ty_lo[it], self.Ty_hi[it]
                )

        self.set_k_interval(Iv(self.c2_orig[36, 21], self.c2_orig[36, 21]))

    def set_k_interval(self, k_iv: Iv):
        c2_lo = self.c2_orig.copy()
        c2_hi = self.c2_orig.copy()
        c2_lo[36, 21] = float(k_iv.lo)
        c2_hi[36, 21] = float(k_iv.hi)
        ds0 = frac_to_iv((self.sk_frac[1] - self.sk_frac[0]) / Fraction(3))
        c2_0 = Iv(c2_lo[0, :], c2_hi[0, :])
        c2_1 = c2_0 + (c2_0 + self.h) * ds0
        c2_lo[1, :], c2_hi[1, :] = c2_1.lo, c2_1.hi
        self.c2_lo = c2_lo
        self.c2_hi = c2_hi

        self.P2_lo = np.zeros((self.ns_c, self.nt_c, 4, 4), dtype=np.float64)
        self.P2_hi = np.zeros((self.ns_c, self.nt_c, 4, 4), dtype=np.float64)
        for is_c in range(self.ns_c):
            for it in range(self.nt_c):
                lo_b = c2_lo[2 * is_c:2 * is_c + 4, 2 * it:2 * it + 4]
                hi_b = c2_hi[2 * is_c:2 * is_c + 4, 2 * it:2 * it + 4]
                self.P2_lo[is_c, it], self.P2_hi[is_c, it] = iv_matmul_2d(
                    lo_b, hi_b, self.Ts_lo[is_c], self.Ts_hi[is_c], self.Ty_lo[it], self.Ty_hi[it]
                )

    def _local_uv(self, is_c, it, s_iv: Iv, y_iv: Iv):
        s0 = frac_to_iv(self.sk_frac[is_c])
        y0 = frac_to_iv(self.tk_frac[it])
        u = Iv(np.maximum(0.0, ((s_iv - s0) * self.ids_p[is_c][1]).lo), np.minimum(1.0, ((s_iv - s0) * self.ids_p[is_c][1]).hi))
        v = Iv(np.maximum(0.0, ((y_iv - y0) * self.idy_p[it][1]).lo), np.minimum(1.0, ((y_iv - y0) * self.idy_p[it][1]).hi))
        return u, v

    def eval_vals(self, is_c, it, s_iv: Iv, y_iv: Iv):
        """0th-order evaluation of f1, g1, f2, g2, Jm1 (= J-1), J, Js on grid s_iv x y_iv."""
        u, v = self._local_uv(is_c, it, s_iv, y_iv)
        P1l, P1h = self.P1_lo[is_c, it], self.P1_hi[is_c, it]
        P2l, P2h = self.P2_lo[is_c, it], self.P2_hi[is_c, it]
        ids, idy = self.ids_p[is_c], self.idy_p[it]

        def d1(da, db):
            return eval_poly2_deriv_grid(P1l, P1h, u, v, da, db, ids[da] * idy[db])

        def d2(da, db):
            return eval_poly2_deriv_grid(P2l, P2h, u, v, da, db, ids[da] * idy[db])

        ns, ny = len(s_iv.lo), len(y_iv.lo)
        Th = HALF_PI * y_iv
        sT, cT = iv_sin(Th), iv_cos(Th)
        emS = iv_exp(-s_iv)
        sinT = Iv(np.broadcast_to(sT.lo[None, :], (ns, ny)), np.broadcast_to(sT.hi[None, :], (ns, ny)))
        cosT = Iv(np.broadcast_to(cT.lo[None, :], (ns, ny)), np.broadcast_to(cT.hi[None, :], (ns, ny)))
        ems = Iv(np.broadcast_to(emS.lo[:, None], (ns, ny)), np.broadcast_to(emS.hi[:, None], (ns, ny)))

        U = d1(0, 0); Us = d1(1, 0); Uss = d1(2, 0); Uy = d1(0, 1); Usy = d1(1, 1)
        Ws = d2(1, 0); Wss = d2(2, 0); Wy = d2(0, 1); Wsy = d2(1, 1)

        d1_v = U + Us
        d2_v = Uy * INV_HALF_PI
        f1 = sinT + d1_v
        g1 = cosT + d2_v
        f2 = ems * Ws - cosT
        g2 = sinT + ems * Wy * INV_HALF_PI
        Jm1 = d1_v * sinT + d2_v * cosT + ems * (f1 * Wy * INV_HALF_PI - g1 * Ws)
        J = 1.0 + Jm1

        f1s = Us + Uss
        g1s = Usy * INV_HALF_PI
        f2s = ems * (Wss - Ws)
        g2s = ems * (Wsy - Wy) * INV_HALF_PI
        Js = f1s * g2 + f1 * g2s - g1s * f2 - g1 * f2s
        return f1, g1, f2, g2, Jm1, J, Js, sinT, cosT

    def eval_t4_s(self, is_c, it, s_iv: Iv, y_iv: Iv):
        """1D Taylor4 with respect to s (holding y in y_iv) of f1, g1, f2, g2, Jm1, J, Js, sinT, cosT."""
        u, v = self._local_uv(is_c, it, s_iv, y_iv)
        P1l, P1h = self.P1_lo[is_c, it], self.P1_hi[is_c, it]
        P2l, P2h = self.P2_lo[is_c, it], self.P2_hi[is_c, it]
        ids, idy = self.ids_p[is_c], self.idy_p[it]

        def d1(da, db):
            return eval_poly2_deriv_grid(P1l, P1h, u, v, da, db, ids[da] * idy[db])

        def d2(da, db):
            return eval_poly2_deriv_grid(P2l, P2h, u, v, da, db, ids[da] * idy[db])

        ns, ny = len(s_iv.lo), len(y_iv.lo)
        z = Iv(np.zeros((ns, ny)))
        Th = HALF_PI * y_iv
        sT, cT = iv_sin(Th), iv_cos(Th)
        sinT = Iv(np.broadcast_to(sT.lo[None, :], (ns, ny)), np.broadcast_to(sT.hi[None, :], (ns, ny)))
        cosT = Iv(np.broadcast_to(cT.lo[None, :], (ns, ny)), np.broadcast_to(cT.hi[None, :], (ns, ny)))
        t_sinT = T4.const(sinT)
        t_cosT = T4.const(cosT)

        s_2d = Iv(np.broadcast_to(s_iv.lo[:, None], (ns, ny)), np.broadcast_to(s_iv.hi[:, None], (ns, ny)))
        t_ems = t4_exp_ax(s_2d, -1.0)

        U0, U1, U2, U3 = d1(0, 0), d1(1, 0), d1(2, 0), d1(3, 0)
        Uy0, Uy1, Uy2, Uy3 = d1(0, 1), d1(1, 1), d1(2, 1), d1(3, 1)
        Ws0, Ws1, Ws2 = d2(1, 0), d2(2, 0), d2(3, 0)
        Wy0, Wy1, Wy2, Wy3 = d2(0, 1), d2(1, 1), d2(2, 1), d2(3, 1)

        t_d1 = t4_from_derivs(U0 + U1, U1 + U2, U2 + U3, U3, z)
        t_d2 = t4_from_derivs(Uy0, Uy1, Uy2, Uy3, z) * INV_HALF_PI
        t_f1 = t_sinT + t_d1
        t_g1 = t_cosT + t_d2
        t_Ws = t4_from_derivs(Ws0, Ws1, Ws2, z, z)
        t_Wy = t4_from_derivs(Wy0, Wy1, Wy2, Wy3, z)
        t_f2 = t_ems * t_Ws - t_cosT
        t_g2 = t_sinT + t_ems * t_Wy * INV_HALF_PI
        t_Jm1 = t_d1 * t_sinT + t_d2 * t_cosT + t_ems * (t_f1 * t_Wy * INV_HALF_PI - t_g1 * t_Ws)
        t_J = t_Jm1 + 1.0

        # Also need Taylor4 of Js = dJ/ds (requires 5th derivative of J -> shift coeffs of t_J plus c5 of J!)
        # Compute c5 of J directly via 5th derivative of t_f1*t_g2 - t_g1*t_f2:
        # Since U, W are cubic in s, d^4/ds^4 of t_d1, t_d2, t_Wy are 0, and d^3/ds^3 of t_Ws is 0!
        # So exact c5 of ems is -ems/120, and we can easily get J^(5):
        # For T4 of Js = (J', J''/1, J'''/2, J''''/6, J^(5)/24):
        # Let's compute J^(5) via Leibniz on Jm1 = d1*sinT + d2*cosT + ems*(f1*Wy*invP - g1*Ws):
        # d1, d2 have 5th deriv 0! Let H = f1*Wy*invP - g1*Ws (polynomial of deg <= 6 in s).
        # H^(k) for k=0..5 from exact product of polynomials of deg <= 3!
        f1_d = [t_f1.c[0], t_f1.c[1], 2.0 * t_f1.c[2], 6.0 * t_f1.c[3], z, z]
        g1_d = [t_g1.c[0], t_g1.c[1], 2.0 * t_g1.c[2], 6.0 * t_g1.c[3], z, z]
        Wy_d = [Wy0 * INV_HALF_PI, Wy1 * INV_HALF_PI, Wy2 * INV_HALF_PI, Wy3 * INV_HALF_PI, z, z]
        Ws_d = [Ws0, Ws1, Ws2, z, z, z]
        binom = [[1], [1, 1], [1, 2, 1], [1, 3, 3, 1], [1, 4, 6, 4, 1], [1, 5, 10, 10, 5, 1]]
        H_d = []
        for k in range(6):
            acc = z
            for j in range(k + 1):
                c_b = float(binom[k][j])
                acc = acc + c_b * (f1_d[j] * Wy_d[k - j] - g1_d[j] * Ws_d[k - j])
            H_d.append(acc)
        # (ems * H)^(5) = ems * sum_{k=0}^5 C(5,k) (-1)^(5-k) H^(k)
        J5 = z
        for k in range(6):
            sgn = -1.0 if ((5 - k) % 2 == 1) else 1.0
            J5 = J5 + (sgn * float(binom[5][k])) * H_d[k]
        J5 = t_ems.c[0] * J5
        t_Js = T4(t_J.c[1], 2.0 * t_J.c[2], 3.0 * t_J.c[3], 4.0 * t_J.c[4], J5 / 24.0)
        return t_f1, t_g1, t_f2, t_g2, t_Jm1, t_J, t_Js, t_sinT, t_cosT

    def eval_t4_y(self, is_c, it, s_iv: Iv, y_iv: Iv):
        """1D Taylor4 with respect to y (holding s in s_iv) of f1, g1, f2, g2, Jm1, J, Js, sinT, cosT."""
        u, v = self._local_uv(is_c, it, s_iv, y_iv)
        P1l, P1h = self.P1_lo[is_c, it], self.P1_hi[is_c, it]
        P2l, P2h = self.P2_lo[is_c, it], self.P2_hi[is_c, it]
        ids, idy = self.ids_p[is_c], self.idy_p[it]

        def d1(da, db):
            return eval_poly2_deriv_grid(P1l, P1h, u, v, da, db, ids[da] * idy[db])

        def d2(da, db):
            return eval_poly2_deriv_grid(P2l, P2h, u, v, da, db, ids[da] * idy[db])

        ns, ny = len(s_iv.lo), len(y_iv.lo)
        z = Iv(np.zeros((ns, ny)))
        y_2d = Iv(np.broadcast_to(y_iv.lo[None, :], (ns, ny)), np.broadcast_to(y_iv.hi[None, :], (ns, ny)))
        t_sinT, t_cosT = t4_sin_cos_ay(y_2d, HALF_PI)

        emS = iv_exp(-s_iv)
        ems = Iv(np.broadcast_to(emS.lo[:, None], (ns, ny)), np.broadcast_to(emS.hi[:, None], (ns, ny)))
        t_ems = T4.const(ems)

        def p1_y(da):
            return t4_from_derivs(d1(da, 0), d1(da, 1), d1(da, 2), d1(da, 3), z)

        def p2_y(da):
            return t4_from_derivs(d2(da, 0), d2(da, 1), d2(da, 2), d2(da, 3), z)

        t_U = p1_y(0); t_Us = p1_y(1); t_Uss = p1_y(2)
        t_Uy = t4_from_derivs(d1(0, 1), d1(0, 2), d1(0, 3), z, z)
        t_Usy = t4_from_derivs(d1(1, 1), d1(1, 2), d1(1, 3), z, z)
        t_Ws = p2_y(1); t_Wss = p2_y(2)
        t_Wy = t4_from_derivs(d2(0, 1), d2(0, 2), d2(0, 3), z, z)
        t_Wsy = t4_from_derivs(d2(1, 1), d2(1, 2), d2(1, 3), z, z)

        t_d1 = t_U + t_Us
        t_d2 = t_Uy * INV_HALF_PI
        t_f1 = t_sinT + t_d1
        t_g1 = t_cosT + t_d2
        t_f2 = t_ems * t_Ws - t_cosT
        t_g2 = t_sinT + t_ems * t_Wy * INV_HALF_PI
        t_Jm1 = t_d1 * t_sinT + t_d2 * t_cosT + t_ems * (t_f1 * t_Wy * INV_HALF_PI - t_g1 * t_Ws)
        t_J = t_Jm1 + 1.0

        t_f1s = t_Us + t_Uss
        t_g1s = t_Usy * INV_HALF_PI
        t_f2s = t_ems * (t_Wss - t_Ws)
        t_g2s = t_ems * (t_Wsy - t_Wy) * INV_HALF_PI
        t_Js = t_f1s * t_g2 + t_f1 * t_g2s - t_g1s * t_f2 - t_g1 * t_f2s
        return t_f1, t_g1, t_f2, t_g2, t_Jm1, t_J, t_Js, t_sinT, t_cosT

    def eval_tip_y(self, it, y_iv: Iv, want_t4=False):
        """Tip s <= -4 (independent of s)."""
        y0 = frac_to_iv(self.tk_frac[it])
        idy = self.idy_p[it]
        v = Iv(np.maximum(0.0, ((y_iv - y0) * idy[1]).lo), np.minimum(1.0, ((y_iv - y0) * idy[1]).hi))
        u0 = Iv(np.zeros(1), np.zeros(1))

        def d1y(db):
            r = eval_poly2_deriv_grid(self.P1_lo[0, it], self.P1_hi[0, it], u0, v, 0, db, idy[db])
            return Iv(r.lo[0], r.hi[0])

        def d2y(db):
            r = eval_poly2_deriv_grid(self.P2_lo[0, it], self.P2_hi[0, it], u0, v, 0, db, idy[db])
            return Iv(r.lo[0], r.hi[0])

        e4 = iv_exp(Iv(4.0))
        if not want_t4:
            Th = HALF_PI * y_iv
            sT, cT = iv_sin(Th), iv_cos(Th)
            U, Uy = d1y(0), d1y(1)
            W, Wy = d2y(0), d2y(1)
            f1 = sT + U
            g1 = cT + Uy * INV_HALF_PI
            f2 = e4 * (W + self.h) - cT
            g2 = sT + e4 * Wy * INV_HALF_PI
            Jm1 = U * sT + (Uy * INV_HALF_PI) * cT + e4 * (f1 * Wy * INV_HALF_PI - g1 * (W + self.h))
            return f1, g1, f2, g2, Jm1, 1.0 + Jm1

        z = Iv(np.zeros_like(y_iv.lo))
        t_sT, t_cT = t4_sin_cos_ay(y_iv, HALF_PI)
        t_U = t4_from_derivs(d1y(0), d1y(1), d1y(2), d1y(3), z)
        t_Uy = t4_from_derivs(d1y(1), d1y(2), d1y(3), z, z)
        t_W = t4_from_derivs(d2y(0) + self.h, d2y(1), d2y(2), d2y(3), z)
        t_Wy = t4_from_derivs(d2y(1), d2y(2), d2y(3), z, z)
        t_f1 = t_sT + t_U
        t_g1 = t_cT + t_Uy * INV_HALF_PI
        t_f2 = t_W * e4 - t_cT
        t_g2 = t_sT + t_Wy * (e4 * INV_HALF_PI)
        t_Jm1 = t_U * t_sT + (t_Uy * INV_HALF_PI) * t_cT + (t_f1 * t_Wy * INV_HALF_PI - t_g1 * t_W) * e4
        return t_f1, t_g1, t_f2, t_g2, t_Jm1, t_Jm1 + 1.0

    def area_excess_rigorous(self, nsub_s=4, nsub_y=4):
        """Rigorous O(r^4) iterated 2-point Gauss-Legendre enclosure of int_Q (J - 1) dX."""
        total = Iv(0.0)
        # Tip s <= -4
        tip_sum = Iv(0.0)
        for it in range(self.nt_c):
            ye = np.linspace(self.tk[it], self.tk[it + 1], nsub_y + 1)
            _, ry, ym, yp, yb = gl2_nodes(ye)
            _, _, _, _, Jm1_m, _ = self.eval_tip_y(it, ym, False)
            _, _, _, _, Jm1_p, _ = self.eval_tip_y(it, yp, False)
            _, _, _, _, t_Jm1, _ = self.eval_tip_y(it, yb, True)
            sub = ry * (Jm1_m + Jm1_p) + EIGHT_OVER_45 * (ry.sqr().sqr() * ry) * t_Jm1.c[4]
            tip_sum = tip_sum + sum_iv_array(sub)
        total = total + 0.5 * iv_exp(Iv(-8.0)) * HALF_PI * tip_sum

        # Grid -4 <= s <= 7
        for is_c in range(self.ns_c):
            se = np.linspace(self.sk[is_c], self.sk[is_c + 1], nsub_s + 1)
            _, rs, sm, sp, sb = gl2_nodes(se)
            s_gl = Iv(np.concatenate([sm.lo, sp.lo]), np.concatenate([sm.hi, sp.hi]))
            e2s_gl = iv_exp(2.0 * s_gl)
            e2s_m = Iv(e2s_gl.lo[:nsub_s, None], e2s_gl.hi[:nsub_s, None])
            e2s_p = Iv(e2s_gl.lo[nsub_s:, None], e2s_gl.hi[nsub_s:, None])

            sb_2d = Iv(np.broadcast_to(sb.lo[:, None], (nsub_s, nsub_y)), np.broadcast_to(sb.hi[:, None], (nsub_s, nsub_y)))
            t_e2s_s = t4_exp_ax(sb_2d, 2.0)
            e2s_b = iv_exp(2.0 * sb)
            e2s_b2d = Iv(np.broadcast_to(e2s_b.lo[:, None], (nsub_s, nsub_y)), np.broadcast_to(e2s_b.hi[:, None], (nsub_s, nsub_y)))

            rs2 = Iv(rs.lo[:, None], rs.hi[:, None])
            rs4 = rs2.sqr().sqr()

            for it in range(self.nt_c):
                ye = np.linspace(self.tk[it], self.tk[it + 1], nsub_y + 1)
                _, ry, ym, yp, yb = gl2_nodes(ye)
                y_gl = Iv(np.concatenate([ym.lo, yp.lo]), np.concatenate([ym.hi, yp.hi]))
                _, _, _, _, Jm1_gl, _, _, _, _ = self.eval_vals(is_c, it, s_gl, y_gl)

                # Sum the 4 GL2 corner evaluations
                g_mm = Iv(Jm1_gl.lo[:nsub_s, :nsub_y], Jm1_gl.hi[:nsub_s, :nsub_y]) * e2s_m
                g_mp = Iv(Jm1_gl.lo[:nsub_s, nsub_y:], Jm1_gl.hi[:nsub_s, nsub_y:]) * e2s_m
                g_pm = Iv(Jm1_gl.lo[nsub_s:, :nsub_y], Jm1_gl.hi[nsub_s:, :nsub_y]) * e2s_p
                g_pp = Iv(Jm1_gl.lo[nsub_s:, nsub_y:], Jm1_gl.hi[nsub_s:, nsub_y:]) * e2s_p

                _, _, _, _, t_Jm1_s, _, _, _, _ = self.eval_t4_s(is_c, it, sb, yb)
                _, _, _, _, t_Jm1_y, _, _, _, _ = self.eval_t4_y(is_c, it, sb, yb)

                c4_s = (t_Jm1_s * t_e2s_s).c[4]
                c4_y = (t_Jm1_y * e2s_b2d).c[4]

                ry2 = Iv(ry.lo[None, :], ry.hi[None, :])
                ry4 = ry2.sqr().sqr()
                sub = HALF_PI * rs2 * ry2 * (
                    (g_mm + g_mp + g_pm + g_pp)
                    + 4.0 * FOUR_OVER_45 * (rs4 * c4_s + ry4 * c4_y)
                )
                total = total + sum_iv_array(sub)
        return total

    def solve_k_rigorous(self, nsub_s=4, nsub_y=4):
        k0 = self.c2_orig[36, 21]
        self.set_k_interval(Iv(k0, k0))
        I0 = self.area_excess_rigorous(nsub_s=nsub_s, nsub_y=nsub_y)

        # Exact slope dI/dk on the 2 supporting cells is_c in {17, 18}, it = 9
        slope = Iv(0.0)
        it = 9
        ye = np.linspace(self.tk[it], self.tk[it + 1], nsub_y + 1)
        _, ry, ym, yp, yb = gl2_nodes(ye)
        y_gl = Iv(np.concatenate([ym.lo, yp.lo]), np.concatenate([ym.hi, yp.hi]))
        ry2 = Iv(ry.lo[None, :], ry.hi[None, :])
        ry4 = ry2.sqr().sqr()

        for is_c in (17, 18):
            se = np.linspace(self.sk[is_c], self.sk[is_c + 1], nsub_s + 1)
            _, rs, sm, sp, sb = gl2_nodes(se)
            s_gl = Iv(np.concatenate([sm.lo, sp.lo]), np.concatenate([sm.hi, sp.hi]))
            e2s_gl = iv_exp(2.0 * s_gl)
            e2s_m = Iv(e2s_gl.lo[:nsub_s, None], e2s_gl.hi[:nsub_s, None])
            e2s_p = Iv(e2s_gl.lo[nsub_s:, None], e2s_gl.hi[nsub_s:, None])
            sb_2d = Iv(np.broadcast_to(sb.lo[:, None], (nsub_s, nsub_y)), np.broadcast_to(sb.hi[:, None], (nsub_s, nsub_y)))
            t_e2s_s = t4_exp_ax(sb_2d, 2.0)
            e2s_b = iv_exp(2.0 * sb)
            e2s_b2d = Iv(np.broadcast_to(e2s_b.lo[:, None], (nsub_s, nsub_y)), np.broadcast_to(e2s_b.hi[:, None], (nsub_s, nsub_y)))
            rs2 = Iv(rs.lo[:, None], rs.hi[:, None])
            rs4 = rs2.sqr().sqr()

            self.set_k_interval(Iv(k0, k0))
            _, _, _, _, J0_gl, _, _, _, _ = self.eval_vals(is_c, it, s_gl, y_gl)
            _, _, _, _, t0_s, _, _, _, _ = self.eval_t4_s(is_c, it, sb, yb)
            _, _, _, _, t0_y, _, _, _, _ = self.eval_t4_y(is_c, it, sb, yb)

            self.set_k_interval(Iv(k0 + 1.0, k0 + 1.0))
            _, _, _, _, J1_gl, _, _, _, _ = self.eval_vals(is_c, it, s_gl, y_gl)
            _, _, _, _, t1_s, _, _, _, _ = self.eval_t4_s(is_c, it, sb, yb)
            _, _, _, _, t1_y, _, _, _, _ = self.eval_t4_y(is_c, it, sb, yb)

            dJ = J1_gl - J0_gl
            g_mm = Iv(dJ.lo[:nsub_s, :nsub_y], dJ.hi[:nsub_s, :nsub_y]) * e2s_m
            g_mp = Iv(dJ.lo[:nsub_s, nsub_y:], dJ.hi[:nsub_s, nsub_y:]) * e2s_m
            g_pm = Iv(dJ.lo[nsub_s:, :nsub_y], dJ.hi[nsub_s:, :nsub_y]) * e2s_p
            g_pp = Iv(dJ.lo[nsub_s:, nsub_y:], dJ.hi[nsub_s:, nsub_y:]) * e2s_p

            c4_s = ((t1_s - t0_s) * t_e2s_s).c[4]
            c4_y = ((t1_y - t0_y) * e2s_b2d).c[4]

            sub = HALF_PI * rs2 * ry2 * ((g_mm + g_mp + g_pm + g_pp) + 4.0 * FOUR_OVER_45 * (rs4 * c4_s + ry4 * c4_y))
            slope = slope + sum_iv_array(sub)

        k_star = Iv(k0, k0) - I0 / slope
        self.set_k_interval(k_star)
        return k_star, slope

    def _gl2_1d_subinterval(self, fn_vals, fn_t4, x0: Iv, x1: Iv):
        """Rigorous 1D GL2 integral of scalar function over [x0, x1] (both Iv)."""
        # Actually for point endpoints x0, x1:
        c = 0.5 * (x0 + x1)
        r = 0.5 * (x1 - x0)
        dx = r * INV_SQRT3
        vm = fn_vals(c - dx)
        vp = fn_vals(c + dx)
        c4 = fn_t4(Iv(np.minimum(x0.lo, x1.lo), np.maximum(x0.hi, x1.hi))).c[4]
        return r * (vm + vp) + EIGHT_OVER_45 * (r.sqr().sqr() * r) * c4

    def compute_A_B_rigorous(self, nsub_s=4, nsub_y=4):
        """
        Rigorous O(r^4) iterated 2-point Gauss-Legendre enclosure of A and B over Q.
        """
        # 1. Tip region s <= -4
        a_tip = Iv(0.0)
        for it in range(self.nt_c):
            ye = np.linspace(self.tk[it], self.tk[it + 1], nsub_y + 1)
            _, ry, ym, yp, yb = gl2_nodes(ye)
            _, _, _, _, _, Jm = self.eval_tip_y(it, ym, False)
            _, _, _, _, _, Jp = self.eval_tip_y(it, yp, False)
            _, _, _, _, _, t_J = self.eval_tip_y(it, yb, True)
            a_tip = a_tip + sum_iv_array(ry * (Jm + Jp) + EIGHT_OVER_45 * (ry.sqr().sqr() * ry) * t_J.c[4])

        A_tip = Iv(0.0); B_tip = Iv(0.0)
        pref_tip = 0.5 * iv_exp(Iv(-8.0)) * HALF_PI
        for it in range(self.nt_c):
            ye = np.linspace(self.tk[it], self.tk[it + 1], nsub_y + 1)
            _, ry, ym, yp, yb = gl2_nodes(ye)
            f1m, g1m, f2m, g2m, _, Jm = self.eval_tip_y(it, ym, False)
            f1p, g1p, f2p, g2p, _, Jp = self.eval_tip_y(it, yp, False)
            tf1, tg1, tf2, tg2, _, tJ = self.eval_tip_y(it, yb, True)

            e1m = Jm * (f1m.sqr() / a_tip + g1m.sqr() * a_tip / Jm.sqr()) - Jm
            e1p = Jp * (f1p.sqr() / a_tip + g1p.sqr() * a_tip / Jp.sqr()) - Jp
            e2m = Jm * (f2m.sqr() / a_tip + g2m.sqr() * a_tip / Jm.sqr()) - Jm
            e2p = Jp * (f2p.sqr() / a_tip + g2p.sqr() * a_tip / Jp.sqr()) - Jp

            te1 = tJ * (tf1.sqr() / a_tip + tg1.sqr() * a_tip / tJ.sqr()) - tJ
            te2 = tJ * (tf2.sqr() / a_tip + tg2.sqr() * a_tip / tJ.sqr()) - tJ

            r5 = ry.sqr().sqr() * ry
            A_tip = A_tip + pref_tip * sum_iv_array(ry * (e1m + e1p) + EIGHT_OVER_45 * r5 * te1.c[4])
            B_tip = B_tip + pref_tip * sum_iv_array(ry * (e2m + e2p) + EIGHT_OVER_45 * r5 * te2.c[4])

        # 2. Grid cells -4 <= s <= 7
        A_grid = Iv(0.0); B_grid = Iv(0.0)
        Rhat2_cur = a_tip * iv_exp(Iv(-8.0))

        # Precompute adaptive y-grids per cell (finer near free surface it=8,9)
        y_info = []
        for it in range(self.nt_c):
            ny = 22 if it == 9 else (6 if it == 8 else nsub_y)
            ye = np.linspace(self.tk[it], self.tk[it + 1], ny + 1)
            _, ry, ym, yp, yb = gl2_nodes(ye)
            y_gl = Iv(np.concatenate([ym.lo, yp.lo]), np.concatenate([ym.hi, yp.hi]))
            y_info.append((ny, ye, ry, ym, yp, yb, y_gl))

        for is_c in range(self.ns_c):
            ns_this = 24 if is_c == 14 else (12 if is_c == 15 else nsub_s)
            se = np.linspace(self.sk[is_c], self.sk[is_c + 1], ns_this + 1)
            for ks in range(ns_this):
                sa, sb_v = se[ks], se[ks + 1]
                sc_v = 0.5 * (sa + sb_v)
                rs_lo = float(min(dn(sb_v - sc_v), dn(sc_v - sa)))
                rs_hi = float(max(up(sb_v - sc_v), up(sc_v - sa)))
                rs = Iv(rs_lo, rs_hi)
                sm = Iv(sc_v) - rs * INV_SQRT3
                sp = Iv(sc_v) + rs * INV_SQRT3
                s_gl = Iv(np.array([sm.lo, sp.lo]), np.array([sm.hi, sp.hi]))  # shape (2,)
                s_box = Iv(np.array([sa]), np.array([sb_v]))                  # shape (1,)

                # --- Pass 1: integrate J and Js over y at s_gl (2 pts) and on s_box (for T4 in s) ---
                a_gl = [Iv(0.0), Iv(0.0)]
                ap_gl = [Iv(0.0), Iv(0.0)]
                # T4 in s of a(s) and a'(s) on s_box:
                a_t4_c = [Iv(0.0) for _ in range(5)]
                ap_t4_c = [Iv(0.0) for _ in range(5)]

                cell_y_cache = []
                for it in range(self.nt_c):
                    ny, ye, ry, ym, yp, yb, y_gl = y_info[it]
                    r5y = ry.sqr().sqr() * ry

                    # Values at (s_gl, y_gl): shape (2, 2*ny)
                    f1_g, g1_g, f2_g, g2_g, _, J_g, Js_g, sT_g, cT_g = self.eval_vals(is_c, it, s_gl, y_gl)
                    # T4 in y at s_gl on y_box: shape (2, ny)
                    _, _, _, _, _, tJ_yg, tJs_yg, _, _ = self.eval_t4_y(is_c, it, s_gl, yb)
                    # T4 in s on (s_box, y_box): shape (1, ny)
                    tf1_s, tg1_s, tf2_s, tg2_s, _, tJ_s, tJs_s, tsT_s, tcT_s = self.eval_t4_s(is_c, it, s_box, yb)
                    # T4 in y on (s_box, y_box): shape (1, ny)
                    tf1_y, tg1_y, tf2_y, tg2_y, _, tJ_y, tJs_y, tsT_y, tcT_y = self.eval_t4_y(is_c, it, s_box, yb)

                    # Full y-subcell integrals at s_gl[0] and s_gl[1]
                    dJ_gl = []
                    dJs_gl = []
                    for idx_s in (0, 1):
                        Jm_v = Iv(J_g.lo[idx_s, :ny], J_g.hi[idx_s, :ny])
                        Jp_v = Iv(J_g.lo[idx_s, ny:], J_g.hi[idx_s, ny:])
                        c4J = Iv(tJ_yg.c[4].lo[idx_s], tJ_yg.c[4].hi[idx_s])
                        dj = ry * (Jm_v + Jp_v) + EIGHT_OVER_45 * r5y * c4J
                        dJ_gl.append(dj)
                        a_gl[idx_s] = a_gl[idx_s] + sum_iv_array(dj)

                        Jsm_v = Iv(Js_g.lo[idx_s, :ny], Js_g.hi[idx_s, :ny])
                        Jsp_v = Iv(Js_g.lo[idx_s, ny:], Js_g.hi[idx_s, ny:])
                        c4Js = Iv(tJs_yg.c[4].lo[idx_s], tJs_yg.c[4].hi[idx_s])
                        djs = ry * (Jsm_v + Jsp_v) + EIGHT_OVER_45 * r5y * c4Js
                        dJs_gl.append(djs)
                        ap_gl[idx_s] = ap_gl[idx_s] + sum_iv_array(djs)

                    # T4 in s of a(s) and a'(s): simply integrate each Taylor coeff in y via box Riemann 2*ry*c_k!
                    for k in range(5):
                        a_t4_c[k] = a_t4_c[k] + sum_iv_array((2.0 * ry) * Iv(tJ_s.c[k].lo[0], tJ_s.c[k].hi[0]))
                        ap_t4_c[k] = ap_t4_c[k] + sum_iv_array((2.0 * ry) * Iv(tJs_s.c[k].lo[0], tJs_s.c[k].hi[0]))

                    cell_y_cache.append((
                        f1_g, g1_g, f2_g, g2_g, J_g, Js_g, sT_g, cT_g,
                        dJ_gl, dJs_gl, tJ_yg, tJs_yg,
                        tf1_s, tg1_s, tf2_s, tg2_s, tJ_s, tJs_s, tsT_s, tcT_s,
                        tf1_y, tg1_y, tf2_y, tg2_y, tJ_y, tJs_y, tsT_y, tcT_y,
                    ))

                t_a_s = T4(*a_t4_c)
                t_ap_s = T4(*ap_t4_c)

                # --- Advance Rhat2(s) to sm, sp, and sb using 1D GL2 ---
                # h(s) = 2 * a(s) * e^{2s}, T4 of h on s_box:
                t_e2s_box = t4_exp_ax(Iv(sa, sb_v), 2.0)
                t_h_box = 2.0 * t_a_s * t_e2s_box
                h_c4 = t_h_box.c[4]

                # Full step [sa, sb]:
                e2s_gl = iv_exp(2.0 * s_gl)
                hm = 2.0 * a_gl[0] * Iv(e2s_gl.lo[0], e2s_gl.hi[0])
                hp = 2.0 * a_gl[1] * Iv(e2s_gl.lo[1], e2s_gl.hi[1])
                r5s = rs.sqr().sqr() * rs
                dR_full = rs * (hm + hp) + EIGHT_OVER_45 * r5s * h_c4
                Rhat2_next = Rhat2_cur + dR_full

                # Sub-steps [sa, sm] and [sa, sp] using 1D GL2 on each sub-interval!
                # Reuse tJ_y.c[4] from s_box x y_box (valid bound on all s in s_box!) for 4x speedup
                def eval_a_at_s(s_pt: Iv):
                    s_arr = Iv(np.array([s_pt.lo]), np.array([s_pt.hi]))
                    acc = Iv(0.0)
                    for it2 in range(self.nt_c):
                        ny2, _, ry2, _, _, _, y_gl2 = y_info[it2]
                        _, _, _, _, _, J2, _, _, _ = self.eval_vals(is_c, it2, s_arr, y_gl2)
                        tJ2_y = cell_y_cache[it2][24]  # tJ_y on s_box x y_box
                        Jm2 = Iv(J2.lo[0, :ny2], J2.hi[0, :ny2])
                        Jp2 = Iv(J2.lo[0, ny2:], J2.hi[0, ny2:])
                        c4_2 = Iv(tJ2_y.c[4].lo[0], tJ2_y.c[4].hi[0])
                        acc = acc + sum_iv_array(ry2 * (Jm2 + Jp2) + EIGHT_OVER_45 * (ry2.sqr().sqr() * ry2) * c4_2)
                    return acc

                Rhat2_gl = []
                for s_end in (sm, sp):
                    c_sub = 0.5 * (Iv(sa) + s_end)
                    r_sub = 0.5 * (s_end - Iv(sa))
                    s1_p = c_sub - r_sub * INV_SQRT3
                    s2_p = c_sub + r_sub * INV_SQRT3
                    h1 = 2.0 * eval_a_at_s(s1_p) * iv_exp(2.0 * s1_p)
                    h2 = 2.0 * eval_a_at_s(s2_p) * iv_exp(2.0 * s2_p)
                    r5_sub = r_sub.sqr().sqr() * r_sub
                    Rhat2_gl.append(Rhat2_cur + r_sub * (h1 + h2) + EIGHT_OVER_45 * r5_sub * h_c4)

                k2_gl = [
                    Rhat2_gl[0] * iv_exp(-2.0 * sm),
                    Rhat2_gl[1] * iv_exp(-2.0 * sp),
                ]

                # Tight enclosure of kappa^2(s) on [sa, sb] via exact ODE (k2)' = 2*(a - k2):
                # At any interior extremum of k2, k2 = a(s), so k2(s) lies in hull(k2(sa), k2(sb), a(s_box))!
                k2_sa = Rhat2_cur * iv_exp(-2.0 * Iv(sa))
                k2_sb = Rhat2_next * iv_exp(-2.0 * Iv(sb_v))
                k2_box = k2_sa.hull(k2_sb).hull(t_a_s.c[0])
                k2_c1 = 2.0 * (t_a_s.c[0] - k2_box)
                k2_c2 = t_a_s.c[1] - k2_c1
                k2_c3 = (2.0 * (t_a_s.c[2] - k2_c2)) / 3.0
                k2_c4 = (t_a_s.c[3] - k2_c3) / 2.0
                t_k2_s = T4(k2_box, k2_c1, k2_c2, k2_c3, k2_c4)

                # --- Pass 2: integrate energy densities e1, e2 over y-cells ---
                cum_J_gl = [Iv(0.0), Iv(0.0)]
                cum_Js_gl = [Iv(0.0), Iv(0.0)]
                # Cumulative box bounds for T4 in s and T4 in y:
                cum_intJ_s = [Iv(0.0) for _ in range(5)]
                cum_intJs_s = [Iv(0.0) for _ in range(5)]

                for it in range(self.nt_c):
                    ny, ye, ry, ym, yp, yb, y_gl = y_info[it]
                    (
                        f1_g, g1_g, f2_g, g2_g, J_g, Js_g, sT_g, cT_g,
                        dJ_gl, dJs_gl, tJ_yg, tJs_yg,
                        tf1_s, tg1_s, tf2_s, tg2_s, tJ_s, tJs_s, tsT_s, tcT_s,
                        tf1_y, tg1_y, tf2_y, tg2_y, tJ_y, tJs_y, tsT_y, tcT_y,
                    ) = cell_y_cache[it]

                    intJ_gl = [np.zeros(2 * ny), np.zeros(2 * ny)]
                    intJ_gl_hi = [np.zeros(2 * ny), np.zeros(2 * ny)]
                    intJs_gl = [np.zeros(2 * ny), np.zeros(2 * ny)]
                    intJs_gl_hi = [np.zeros(2 * ny), np.zeros(2 * ny)]

                    y_sub_lo = []
                    y_sub_hi = []
                    r_sub_list = []
                    for q in range(ny):
                        ya = Iv(ye[q])
                        for y_end in (Iv(ym.lo[q], ym.hi[q]), Iv(yp.lo[q], yp.hi[q])):
                            c_q = 0.5 * (ya + y_end)
                            r_q = 0.5 * (y_end - ya)
                            y1 = c_q - r_q * INV_SQRT3
                            y2 = c_q + r_q * INV_SQRT3
                            y_sub_lo.extend([y1.lo, y2.lo])
                            y_sub_hi.extend([y1.hi, y2.hi])
                            r_sub_list.append(r_q)
                    y_sub_iv = Iv(np.array(y_sub_lo), np.array(y_sub_hi))
                    _, _, _, _, _, J_ysub, Js_ysub, _, _ = self.eval_vals(is_c, it, s_gl, y_sub_iv)

                    for idx_s in (0, 1):
                        for q in range(ny):
                            c4J_q = Iv(tJ_yg.c[4].lo[idx_s, q], tJ_yg.c[4].hi[idx_s, q])
                            c4Js_q = Iv(tJs_yg.c[4].lo[idx_s, q], tJs_yg.c[4].hi[idx_s, q])
                            for m_idx, target_col in ((0, q), (1, ny + q)):
                                r_q = r_sub_list[2 * q + m_idx]
                                r5_q = r_q.sqr().sqr() * r_q
                                k0_i = 4 * q + 2 * m_idx
                                j1 = Iv(J_ysub.lo[idx_s, k0_i], J_ysub.hi[idx_s, k0_i])
                                j2 = Iv(J_ysub.lo[idx_s, k0_i + 1], J_ysub.hi[idx_s, k0_i + 1])
                                partJ = r_q * (j1 + j2) + EIGHT_OVER_45 * r5_q * c4J_q
                                vJ = (cum_J_gl[idx_s] + partJ) * HALF_PI
                                intJ_gl[idx_s][target_col] = vJ.lo
                                intJ_gl_hi[idx_s][target_col] = vJ.hi

                                js1 = Iv(Js_ysub.lo[idx_s, k0_i], Js_ysub.hi[idx_s, k0_i])
                                js2 = Iv(Js_ysub.lo[idx_s, k0_i + 1], Js_ysub.hi[idx_s, k0_i + 1])
                                partJs = r_q * (js1 + js2) + EIGHT_OVER_45 * r5_q * c4Js_q
                                vJs = (cum_Js_gl[idx_s] + partJs) * HALF_PI
                                intJs_gl[idx_s][target_col] = vJs.lo
                                intJs_gl_hi[idx_s][target_col] = vJs.hi

                            cum_J_gl[idx_s] = cum_J_gl[idx_s] + Iv(dJ_gl[idx_s].lo[q], dJ_gl[idx_s].hi[q])
                            cum_Js_gl[idx_s] = cum_Js_gl[idx_s] + Iv(dJs_gl[idx_s].lo[q], dJs_gl[idx_s].hi[q])

                    # Evaluate energy density at the 4 GL2 points (2 in s x 2 in y) per y-subcell!
                    e1_gl_sum = Iv(np.zeros(ny))
                    e2_gl_sum = Iv(np.zeros(ny))
                    for idx_s in (0, 1):
                        a_s = a_gl[idx_s]; ap_s = ap_gl[idx_s]; k2_s = k2_gl[idx_s]
                        e2s_s = Iv(e2s_gl.lo[idx_s], e2s_gl.hi[idx_s])
                        f1v = Iv(f1_g.lo[idx_s], f1_g.hi[idx_s])
                        g1v = Iv(g1_g.lo[idx_s], g1_g.hi[idx_s])
                        f2v = Iv(f2_g.lo[idx_s], f2_g.hi[idx_s])
                        g2v = Iv(g2_g.lo[idx_s], g2_g.hi[idx_s])
                        Jv = Iv(J_g.lo[idx_s], J_g.hi[idx_s])
                        sTv = Iv(sT_g.lo[idx_s], sT_g.hi[idx_s])
                        cTv = Iv(cT_g.lo[idx_s], cT_g.hi[idx_s])
                        iJv = Iv(intJ_gl[idx_s], intJ_gl_hi[idx_s])
                        iJsv = Iv(intJs_gl[idx_s], intJs_gl_hi[idx_s])

                        hatTh = iJv / a_s
                        ds_hatTh = iJsv / a_s - (ap_s / a_s) * hatTh

                        a2 = a_s.sqr()
                        alpha2 = k2_s / a2
                        beta2 = a2 / (k2_s * Jv.sqr())

                        d1v = f1v - sTv; d2v = g1v - cTv
                        cr1 = g1v * ds_hatTh / Jv
                        br1 = (
                            (alpha2 - 1.0) * sTv.sqr() + (beta2 - 1.0) * cTv.sqr()
                            + alpha2 * (2.0 * sTv * d1v + d1v.sqr())
                            + beta2 * (2.0 * cTv * d2v + d2v.sqr())
                            + k2_s * (cr1.sqr() - 2.0 * (f1v / a_s) * cr1)
                        )
                        e1v = Jv * br1 * e2s_s

                        d1v2 = f2v + cTv; d2v2 = g2v - sTv
                        cr2 = g2v * ds_hatTh / Jv
                        br2 = (
                            (alpha2 - 1.0) * cTv.sqr() + (beta2 - 1.0) * sTv.sqr()
                            + alpha2 * (-2.0 * cTv * d1v2 + d1v2.sqr())
                            + beta2 * (2.0 * sTv * d2v2 + d2v2.sqr())
                            + k2_s * (cr2.sqr() - 2.0 * (f2v / a_s) * cr2)
                        )
                        e2v = Jv * br2 * e2s_s

                        e1_gl_sum = e1_gl_sum + Iv(e1v.lo[:ny], e1v.hi[:ny]) + Iv(e1v.lo[ny:], e1v.hi[ny:])
                        e2_gl_sum = e2_gl_sum + Iv(e2v.lo[:ny], e2v.hi[:ny]) + Iv(e2v.lo[ny:], e2v.hi[ny:])

                    # --- Remainder in s (T4 in s on s_box x y_box) ---
                    iJ_s_c = [np.zeros((1, ny)) for _ in range(5)]
                    iJ_s_hi = [np.zeros((1, ny)) for _ in range(5)]
                    iJs_s_c = [np.zeros((1, ny)) for _ in range(5)]
                    iJs_s_hi = [np.zeros((1, ny)) for _ in range(5)]
                    for q in range(ny):
                        dy_q = Iv(0.0, 2.0 * ry.hi[q])
                        full_dy_q = 2.0 * Iv(ry.lo[q], ry.hi[q])
                        for k in range(5):
                            v_jk = Iv(tJ_s.c[k].lo[0, q], tJ_s.c[k].hi[0, q])
                            bx = (cum_intJ_s[k] + dy_q * v_jk) * HALF_PI
                            iJ_s_c[k][0, q], iJ_s_hi[k][0, q] = bx.lo, bx.hi
                            cum_intJ_s[k] = cum_intJ_s[k] + full_dy_q * v_jk

                            v_jsk = Iv(tJs_s.c[k].lo[0, q], tJs_s.c[k].hi[0, q])
                            bx2 = (cum_intJs_s[k] + dy_q * v_jsk) * HALF_PI
                            iJs_s_c[k][0, q], iJs_s_hi[k][0, q] = bx2.lo, bx2.hi
                            cum_intJs_s[k] = cum_intJs_s[k] + full_dy_q * v_jsk

                    t_iJ_s = T4(*(Iv(iJ_s_c[k], iJ_s_hi[k]) for k in range(5)))
                    t_iJs_s = T4(*(Iv(iJs_s_c[k], iJs_s_hi[k]) for k in range(5)))

                    def bcast_t4(t_sc: T4):
                        return T4(*(Iv(np.full((1, ny), x.lo), np.full((1, ny), x.hi)) for x in t_sc.c))

                    ta_s_2d = bcast_t4(t_a_s)
                    tap_s_2d = bcast_t4(t_ap_s)
                    tk2_s_2d = bcast_t4(t_k2_s)
                    te2s_s_2d = bcast_t4(t_e2s_box)

                    t_hatTh_s = t_iJ_s / ta_s_2d
                    t_ds_s = t_iJs_s / ta_s_2d - (tap_s_2d / ta_s_2d) * t_hatTh_s

                    ta2_s = ta_s_2d.sqr()
                    t_al2_s = tk2_s_2d / ta2_s
                    t_be2_s = ta2_s / (tk2_s_2d * tJ_s.sqr())

                    td1_s = tf1_s - tsT_s; td2_s = tg1_s - tcT_s
                    tcr1_s = tg1_s * t_ds_s / tJ_s
                    tbr1_s = (
                        (t_al2_s - 1.0) * tsT_s.sqr() + (t_be2_s - 1.0) * tcT_s.sqr()
                        + t_al2_s * (2.0 * tsT_s * td1_s + td1_s.sqr())
                        + t_be2_s * (2.0 * tcT_s * td2_s + td2_s.sqr())
                        + tk2_s_2d * (tcr1_s.sqr() - 2.0 * (tf1_s / ta_s_2d) * tcr1_s)
                    )
                    te1_s = tJ_s * tbr1_s * te2s_s_2d

                    td1_s2 = tf2_s + tcT_s; td2_s2 = tg2_s - tsT_s
                    tcr2_s = tg2_s * t_ds_s / tJ_s
                    tbr2_s = (
                        (t_al2_s - 1.0) * tcT_s.sqr() + (t_be2_s - 1.0) * tsT_s.sqr()
                        + t_al2_s * (-2.0 * tcT_s * td1_s2 + td1_s2.sqr())
                        + t_be2_s * (2.0 * tsT_s * td2_s2 + td2_s2.sqr())
                        + tk2_s_2d * (tcr2_s.sqr() - 2.0 * (tf2_s / ta_s_2d) * tcr2_s)
                    )
                    te2_s = tJ_s * tbr2_s * te2s_s_2d

                    # --- Remainder in y (T4 in y on s_box x y_box) ---
                    # Here a, ap, k2, e2s are constants in y!
                    # d/dy (int_0^Th J dTh') = HALF_PI * J -> T4 of int_0^Th J in y has c_k = HALF_PI * tJ_y.c[k-1] / k!
                    t_iJ_y = T4(Iv(iJ_s_c[0], iJ_s_hi[0]), HALF_PI * tJ_y.c[0], HALF_PI * tJ_y.c[1] / 2.0, HALF_PI * tJ_y.c[2] / 3.0, HALF_PI * tJ_y.c[3] / 4.0)
                    t_iJs_y = T4(Iv(iJs_s_c[0], iJs_s_hi[0]), HALF_PI * tJs_y.c[0], HALF_PI * tJs_y.c[1] / 2.0, HALF_PI * tJs_y.c[2] / 3.0, HALF_PI * tJs_y.c[3] / 4.0)

                    a_box_iv = Iv(np.full((1, ny), t_a_s.c[0].lo), np.full((1, ny), t_a_s.c[0].hi))
                    ap_box_iv = Iv(np.full((1, ny), t_ap_s.c[0].lo), np.full((1, ny), t_ap_s.c[0].hi))
                    k2_box_iv = Iv(np.full((1, ny), t_k2_s.c[0].lo), np.full((1, ny), t_k2_s.c[0].hi))
                    e2s_box_iv = Iv(np.full((1, ny), t_e2s_box.c[0].lo), np.full((1, ny), t_e2s_box.c[0].hi))

                    t_hatTh_y = t_iJ_y / a_box_iv
                    t_ds_y = t_iJs_y / a_box_iv - (ap_box_iv / a_box_iv) * t_hatTh_y

                    a2_b = a_box_iv.sqr()
                    al2_b = k2_box_iv / a2_b
                    t_be2_y = T4.const(a2_b / k2_box_iv) / tJ_y.sqr()

                    td1_y = tf1_y - tsT_y; td2_y = tg1_y - tcT_y
                    tcr1_y = tg1_y * t_ds_y / tJ_y
                    tbr1_y = (
                        (al2_b - 1.0) * tsT_y.sqr() + (t_be2_y - 1.0) * tcT_y.sqr()
                        + al2_b * (2.0 * tsT_y * td1_y + td1_y.sqr())
                        + t_be2_y * (2.0 * tcT_y * td2_y + td2_y.sqr())
                        + k2_box_iv * (tcr1_y.sqr() - 2.0 * (tf1_y / a_box_iv) * tcr1_y)
                    )
                    te1_y = tJ_y * tbr1_y * e2s_box_iv

                    td1_y2 = tf2_y + tcT_y; td2_y2 = tg2_y - tsT_y
                    tcr2_y = tg2_y * t_ds_y / tJ_y
                    tbr2_y = (
                        (al2_b - 1.0) * tcT_y.sqr() + (t_be2_y - 1.0) * tsT_y.sqr()
                        + al2_b * (-2.0 * tcT_y * td1_y2 + td1_y2.sqr())
                        + t_be2_y * (2.0 * tsT_y * td2_y2 + td2_y2.sqr())
                        + k2_box_iv * (tcr2_y.sqr() - 2.0 * (tf2_y / a_box_iv) * tcr2_y)
                    )
                    te2_y = tJ_y * tbr2_y * e2s_box_iv

                    rs4 = rs.sqr().sqr()
                    ry4 = ry.sqr().sqr()
                    c4_e1_s = Iv(te1_s.c[4].lo[0], te1_s.c[4].hi[0])
                    c4_e1_y = Iv(te1_y.c[4].lo[0], te1_y.c[4].hi[0])
                    c4_e2_s = Iv(te2_s.c[4].lo[0], te2_s.c[4].hi[0])
                    c4_e2_y = Iv(te2_y.c[4].lo[0], te2_y.c[4].hi[0])

                    sub_A = HALF_PI * rs * ry * (e1_gl_sum + 4.0 * FOUR_OVER_45 * (rs4 * c4_e1_s + ry4 * c4_e1_y))
                    sub_B = HALF_PI * rs * ry * (e2_gl_sum + 4.0 * FOUR_OVER_45 * (rs4 * c4_e2_s + ry4 * c4_e2_y))

                    A_grid = A_grid + sum_iv_array(sub_A)
                    B_grid = B_grid + sum_iv_array(sub_B)

                Rhat2_cur = Rhat2_next

        return A_tip + A_grid, B_tip + B_grid

    def verify_properties_rigorous(self):
        res = {}
        res["axis"] = bool(np.all(self.c1[:, 0] == 0.0))
        idx_s0 = int(np.where(self.sk == 0.0)[0][0])
        res["(a)"] = bool(np.all(self.c1[:2 * idx_s0 + 1, -1] == -1.0))
        res["(b)"] = bool(np.all(self.c1[0, :] == self.c1[1, :]))
        res["(c)"] = bool(np.all(self.c1[-2:, :] == 0.0) and np.all(self.c2_lo[-2:, :] == 0.0) and np.all(self.c2_hi[-2:, :] == 0.0))

        # (f) psi_2(1, pi/2) = W(0, 1): evaluate exact polynomial at s=0 (u=0 of cell idx_s0), y=1 (v=1 of cell -1)
        P2_f_lo = self.P2_lo[idx_s0, self.nt_c - 1]
        P2_f_hi = self.P2_hi[idx_s0, self.nt_c - 1]
        psi2_end = Iv(0.0)
        for b in range(4):
            psi2_end = psi2_end + Iv(P2_f_lo[0, b], P2_f_hi[0, b])
        res["(f)"] = bool((psi2_end + self.h).lo > 0.0)
        res["(f)_val"] = (float(psi2_end.lo), float(psi2_end.hi))

        # (d) J >= 0.988 everywhere on Q using centered form (mean value theorem)
        min_J_lo = np.inf
        for it in range(self.nt_c):
            ye = np.linspace(self.tk[it], self.tk[it + 1], 33)
            yc = 0.5 * (ye[:-1] + ye[1:])
            ry = np.maximum(up(ye[1:] - yc), up(yc - ye[:-1]))
            _, _, _, _, _, Jc = self.eval_tip_y(it, Iv(yc, yc), False)
            _, _, _, _, _, tJb = self.eval_tip_y(it, Iv(ye[:-1], ye[1:]), True)
            J_mv = Jc + Iv(-ry, ry) * tJb.c[1]
            min_J_lo = min(min_J_lo, float(np.min(J_mv.lo)))
        for is_c in range(self.ns_c):
            ns_d = 16 if is_c in (14, 15) else 8
            se = np.linspace(self.sk[is_c], self.sk[is_c + 1], ns_d + 1)
            sc = 0.5 * (se[:-1] + se[1:])
            rs = np.maximum(up(se[1:] - sc), up(sc - se[:-1]))
            for it in range(self.nt_c):
                ny_d = 16 if it == 9 else 8
                ye = np.linspace(self.tk[it], self.tk[it + 1], ny_d + 1)
                yc = 0.5 * (ye[:-1] + ye[1:])
                ry = np.maximum(up(ye[1:] - yc), up(yc - ye[:-1]))
                _, _, _, _, _, Jc, _, _, _ = self.eval_vals(is_c, it, Iv(sc, sc), Iv(yc, yc))
                _, _, _, _, _, tJs_b, _, _, _ = self.eval_t4_s(is_c, it, Iv(se[:-1], se[1:]), Iv(ye[:-1], ye[1:]))
                _, _, _, _, _, tJy_b, _, _, _ = self.eval_t4_y(is_c, it, Iv(se[:-1], se[1:]), Iv(ye[:-1], ye[1:]))
                J_mv = Jc + Iv(-rs[:, None], rs[:, None]) * tJs_b.c[1] + Iv(-ry[None, :], ry[None, :]) * tJy_b.c[1]
                min_J_lo = min(min_J_lo, float(np.min(J_mv.lo)))
        res["(d)"] = bool(min_J_lo >= 0.988)
        res["(d)_min_J_lo"] = min_J_lo

        P1_free_lo = self.P1_lo[idx_s0, self.nt_c - 1]
        P1_free_hi = self.P1_hi[idx_s0, self.nt_c - 1]
        p_a = [Iv(0.0) for _ in range(4)]
        for a in range(4):
            acc = Iv(1.0) if a == 0 else Iv(0.0)
            for b in range(4):
                acc = acc + Iv(P1_free_lo[a, b], P1_free_hi[a, b])
            p_a[a] = acc
        b2 = p_a[0] + (2.0 * p_a[1] + p_a[2]) / 3.0
        b3 = p_a[0] + p_a[1] + p_a[2] + p_a[3]
        c1_zero_exact = (self.c1[2 * idx_s0, -1] == -1.0) and (self.c1[2 * idx_s0 + 1, -1] == -1.0)
        first_cell_ok = c1_zero_exact and (b2.lo > 0.0) and (b3.lo >= b2.hi)

        min_f1_beyond = np.inf
        for is_c in range(idx_s0 + 1, self.ns_c):
            se = np.linspace(self.sk[is_c], self.sk[is_c + 1], 33)
            f1v, _, _, _, _, _, _, _, _ = self.eval_vals(is_c, self.nt_c - 1, Iv(se[:-1], se[1:]), Iv(np.array([1.0]), np.array([1.0])))
            min_f1_beyond = min(min_f1_beyond, float(np.min(f1v.lo)))
        res["(e)"] = bool(first_cell_ok and min_f1_beyond > 0.0)
        res["(e)_bernstein_b2_b3"] = ((float(b2.lo), float(b2.hi)), (float(b3.lo), float(b3.hi)))
        res["(e)_min_beyond_lo"] = min_f1_beyond
        return res


def main():
    t0 = time.time()
    print("=" * 72, flush=True)
    print("PART 3B RIGOROUS VERIFICATION: Proposition 12 (crease_map.npz)", flush=True)
    print("=" * 72, flush=True)

    rc = RigorousCrease()
    k_star, slope = rc.solve_k_rigorous(nsub_s=10, nsub_y=10)
    print(f"k* in [{k_star.lo:.12f}, {k_star.hi:.12f}] (width = {k_star.hi - k_star.lo:.3e})", flush=True)
    print(f"Area slope in [{slope.lo:.10f}, {slope.hi:.10f}]", flush=True)

    A, B = rc.compute_A_B_rigorous(nsub_s=4, nsub_y=4)
    lam = frac_to_iv(Fraction(6474, 10000))
    lam4 = lam.sqr().sqr()
    T = lam4 * A + B

    print(f"A in [{A.lo:.10f}, {A.hi:.10f}] (width = {A.hi - A.lo:.3e})", flush=True)
    print(f"B in [{B.lo:.10f}, {B.hi:.10f}] (width = {B.hi - B.lo:.3e})", flush=True)
    print(f"lam^4 A + B (at lam=0.6474) in [{T.lo:+.10e}, {T.hi:+.10e}]", flush=True)
    print(f"Strictly negative? {bool(T.hi < 0.0)}", flush=True)

    props = rc.verify_properties_rigorous()
    print("\n[Rigorous Properties (a)-(f)]", flush=True)
    for k, v in props.items():
        print(f"  {k}: {v}", flush=True)

    all_ok = bool(T.hi < 0.0) and all(props[k] for k in ["axis", "(a)", "(b)", "(c)", "(d)", "(e)", "(f)"])
    print(f"\n==> OVERALL Proposition 12: {'RIGOROUSLY VERIFIED' if all_ok else 'FAILED'} in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
