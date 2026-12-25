"""
Part 3A: Rigorous interval-arithmetic verification of Theorem 9 (lambda = 0.76,
all 6 regions) and Proposition 11 (lambda = 0.69, no overhang, all 4 regions).

Fast vectorized implementation:
- Exact rational normalization at the origin (fractions.Fraction -> tight Iv).
- Exact rational B-spline-to-monomial conversion per cell.
- Factored 3-step (4+4+4) interval polynomial contraction (exact dn/up rounding).
- Self-contained outward-rounded interval arithmetic (iv.py) with Taylor-series
  exp/sin/cos (no reliance on libm rounding).
- Region (2) (origin cube |tau|,|theta|,|e| <= eps0) verified via 9x9 Taylor
  integral-remainder quadratic form on each of the 4 sign octants (theta >= 0).
- Regions (1), (3), (4), (5), (6) verified via 1st-order Taylor polynomial
  enclosure M(c + d) in M(c) + sum_k d_k M_k(c) + [-E, +E] (where E = O(r^2)
  from 2nd-order automatic differentiation on the box), checking positive
  definiteness at all 2^d box corners via rigorous interval LDL^T / Rump check.
"""

import json
import time
from fractions import Fraction
from pathlib import Path
import numpy as np

from iv import (
    Iv, dn, up, frac_to_iv,
    iv_exp_scalar_or_array as iv_exp,
    iv_cos, iv_sin, interval_ldlt_pd,
)


DATA_DIR = Path(__file__).resolve().parent.parent / "crease_numerics"


# --- 3-variable 2nd-order interval jet ---

class Jet3:
    __slots__ = ("f", "g", "h")

    def __init__(self, f: Iv, g, h):
        self.f = f
        self.g = g
        self.h = h

    @staticmethod
    def const(val: Iv, B: int):
        v = Iv.ensure(val)
        if v.lo.ndim == 0:
            v = Iv(np.full(B, v.lo), np.full(B, v.hi))
        z = Iv(np.zeros(B), np.zeros(B))
        return Jet3(v, (z, z, z), (z, z, z, z, z, z))

    @staticmethod
    def var(val: Iv, axis: int):
        B = val.lo.shape[0]
        z = Iv(np.zeros(B), np.zeros(B))
        o = Iv(np.ones(B), np.ones(B))
        g = (o if axis == 0 else z, o if axis == 1 else z, o if axis == 2 else z)
        return Jet3(val, g, (z, z, z, z, z, z))

    def __neg__(self):
        return Jet3(-self.f, tuple(-x for x in self.g), tuple(-x for x in self.h))

    def __add__(self, other):
        if isinstance(other, Jet3):
            return Jet3(
                self.f + other.f,
                tuple(a + b for a, b in zip(self.g, other.g)),
                tuple(a + b for a, b in zip(self.h, other.h)),
            )
        return Jet3(self.f + other, self.g, self.h)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if isinstance(other, Jet3):
            return Jet3(
                self.f - other.f,
                tuple(a - b for a, b in zip(self.g, other.g)),
                tuple(a - b for a, b in zip(self.h, other.h)),
            )
        return Jet3(self.f - other, self.g, self.h)

    def __rsub__(self, other):
        if isinstance(other, Jet3):
            return other.__sub__(self)
        return Jet3(other - self.f, tuple(-x for x in self.g), tuple(-x for x in self.h))

    def __mul__(self, other):
        if isinstance(other, Jet3):
            f = self.f * other.f
            g0 = self.g[0] * other.f + self.f * other.g[0]
            g1 = self.g[1] * other.f + self.f * other.g[1]
            g2 = self.g[2] * other.f + self.f * other.g[2]
            pairs = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
            h = tuple(
                self.h[k] * other.f
                + self.g[i] * other.g[j]
                + self.g[j] * other.g[i]
                + self.f * other.h[k]
                for k, (i, j) in enumerate(pairs)
            )
            return Jet3(f, (g0, g1, g2), h)
        o = Iv.ensure(other)
        return Jet3(self.f * o, tuple(x * o for x in self.g), tuple(x * o for x in self.h))

    def __rmul__(self, other):
        return self.__mul__(other)

    def sqr(self):
        f = self.f.sqr()
        two_f = 2.0 * self.f
        g = tuple(two_f * x for x in self.g)
        pairs = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
        h = tuple(
            two_f * self.h[k] + (2.0 * self.g[i].sqr() if i == j else 2.0 * self.g[i] * self.g[j])
            for k, (i, j) in enumerate(pairs)
        )
        return Jet3(f, g, h)


def jet_exp(x: Jet3) -> Jet3:
    ef = iv_exp(x.f)
    g = tuple(ef * gi for gi in x.g)
    pairs = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
    h = tuple(ef * (x.h[k] + (x.g[i].sqr() if i == j else x.g[i] * x.g[j])) for k, (i, j) in enumerate(pairs))
    return Jet3(ef, g, h)


def jet_cos(x: Jet3) -> Jet3:
    cf = iv_cos(x.f)
    sf = iv_sin(x.f)
    nsf = -sf
    ncf = -cf
    g = tuple(nsf * gi for gi in x.g)
    pairs = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
    h = tuple(nsf * x.h[k] + ncf * (x.g[i].sqr() if i == j else x.g[i] * x.g[j]) for k, (i, j) in enumerate(pairs))
    return Jet3(cf, g, h)


# --- Exact rational 1D polynomial arithmetic ---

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


def exact_bspline_cell_matrices(nodes_frac):
    t = [nodes_frac[0]] * 3 + list(nodes_frac) + [nodes_frac[-1]] * 3
    n_cells = len(nodes_frac) - 1
    mats = []
    for s in range(n_cells):
        idx = s + 3
        x0 = nodes_frac[s]
        dx = nodes_frac[s + 1] - x0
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
        M = [[polys[j][a] for j in range(4)] for a in range(4)]
        mats.append(M)
    return mats


def iv_matmul_tensor3(C_lo, C_hi, Tt_lo, Tt_hi, Th_lo, Th_hi, Te_lo, Te_hi):
    C = Iv(C_lo, C_hi)
    res1_lo = np.zeros((4, 4, 4), dtype=np.float64)
    res1_hi = np.zeros((4, 4, 4), dtype=np.float64)
    for a2 in range(4):
        acc = Iv(np.zeros((4, 4)), np.zeros((4, 4)))
        for k in range(4):
            acc = acc + Iv(C.lo[:, :, k], C.hi[:, :, k]) * Iv(Te_lo[a2, k], Te_hi[a2, k])
        res1_lo[:, :, a2] = acc.lo
        res1_hi[:, :, a2] = acc.hi

    res2_lo = np.zeros((4, 4, 4), dtype=np.float64)
    res2_hi = np.zeros((4, 4, 4), dtype=np.float64)
    for a1 in range(4):
        acc = Iv(np.zeros((4, 4)), np.zeros((4, 4)))
        for j in range(4):
            acc = acc + Iv(res1_lo[:, j, :], res1_hi[:, j, :]) * Iv(Th_lo[a1, j], Th_hi[a1, j])
        res2_lo[:, a1, :] = acc.lo
        res2_hi[:, a1, :] = acc.hi

    res3_lo = np.zeros((4, 4, 4), dtype=np.float64)
    res3_hi = np.zeros((4, 4, 4), dtype=np.float64)
    for a0 in range(4):
        acc = Iv(np.zeros((4, 4)), np.zeros((4, 4)))
        for i in range(4):
            acc = acc + Iv(res2_lo[i, :, :], res2_hi[i, :, :]) * Iv(Tt_lo[a0, i], Tt_hi[a0, i])
        res3_lo[a0, :, :] = acc.lo
        res3_hi[a0, :, :] = acc.hi
    return res3_lo, res3_hi


def iv_matmul_tensor2(C_lo, C_hi, Tt_lo, Tt_hi, Th_lo, Th_hi):
    res1_lo = np.zeros((4, 4), dtype=np.float64)
    res1_hi = np.zeros((4, 4), dtype=np.float64)
    for a1 in range(4):
        acc = Iv(np.zeros(4), np.zeros(4))
        for j in range(4):
            acc = acc + Iv(C_lo[:, j], C_hi[:, j]) * Iv(Th_lo[a1, j], Th_hi[a1, j])
        res1_lo[:, a1] = acc.lo
        res1_hi[:, a1] = acc.hi

    res2_lo = np.zeros((4, 4), dtype=np.float64)
    res2_hi = np.zeros((4, 4), dtype=np.float64)
    for a0 in range(4):
        acc = Iv(np.zeros(4), np.zeros(4))
        for i in range(4):
            acc = acc + Iv(res1_lo[i, :], res1_hi[i, :]) * Iv(Tt_lo[a0, i], Tt_hi[a0, i])
        res2_lo[a0, :] = acc.lo
        res2_hi[a0, :] = acc.hi
    return res2_lo, res2_hi


# --- Fast factored 1D basis vectors and batched 3-step contractions ---

def make_basis_1d(x: Iv):
    """
    Build the 4 derivative-order basis matrices for cubic polynomials in x in [0,1]:
    D[0] = [1, x, x^2, x^3]
    D[1] = [0, 1, 2x, 3x^2]
    D[2] = [0, 0, 2, 6x]
    D[3] = [0, 0, 0, 6]
    Returns (lo, hi) each of shape (4, B, 4) where axis 0 is derivative order 0..3.
    """
    B = x.lo.shape[0]
    x2 = x.sqr()
    x3 = x2 * x
    two_x = 2.0 * x
    three_x2 = 3.0 * x2
    six_x = 6.0 * x
    lo = np.zeros((4, B, 4), dtype=np.float64)
    hi = np.zeros((4, B, 4), dtype=np.float64)
    # order 0
    lo[0, :, 0] = hi[0, :, 0] = 1.0
    lo[0, :, 1], hi[0, :, 1] = x.lo, x.hi
    lo[0, :, 2], hi[0, :, 2] = x2.lo, x2.hi
    lo[0, :, 3], hi[0, :, 3] = x3.lo, x3.hi
    # order 1
    lo[1, :, 1] = hi[1, :, 1] = 1.0
    lo[1, :, 2], hi[1, :, 2] = two_x.lo, two_x.hi
    lo[1, :, 3], hi[1, :, 3] = three_x2.lo, three_x2.hi
    # order 2
    lo[2, :, 2] = hi[2, :, 2] = 2.0
    lo[2, :, 3], hi[2, :, 3] = six_x.lo, six_x.hi
    # order 3
    lo[3, :, 3] = hi[3, :, 3] = 6.0
    return lo, hi


def _iv_contract_last4(A_lo, A_hi, V_lo, V_hi):
    """
    Exact outward-rounded contraction sum_{k=0}^3 A[..., k] * V[..., k]
    where A and V broadcast on leading dimensions and have last dim 4.
    """
    acc = Iv(A_lo[..., 0], A_hi[..., 0]) * Iv(V_lo[..., 0], V_hi[..., 0])
    for k in (1, 2, 3):
        acc = acc + Iv(A_lo[..., k], A_hi[..., k]) * Iv(V_lo[..., k], V_hi[..., k])
    return acc.lo, acc.hi


def eval_all_poly3_derivs(P_lo, P_hi, U_lo, U_hi, V_lo, V_hi, W_lo, W_hi, idt_p, idh_p, ide_p):
    """
    Factored evaluation of ALL partial derivatives (da, db, dc) with da+db+dc <= 3
    for a stack of F=6 3D cubic polynomials P of shape (F, 4, 4, 4) simultaneously!
    Returns dict[(da, db, dc)] -> Iv of shape (F, B).
    Total contractions: 4 (w) + 10 (v) + 20 (u) = 34 batched vectorized contractions
    for ALL 6 splines and ALL 20 partial derivatives up to order 3!
    """
    F = P_lo.shape[0]
    B = U_lo.shape[1]

    # Step 1: contract axis 3 (w) for dc = 0..3 -> Cw[dc] has shape (F, B, 4, 4)
    Cw_lo = [None] * 4
    Cw_hi = [None] * 4
    for dc in range(4):
        # P: (F, 1, 4, 4, 4), W[dc]: (1, B, 1, 1, 4)
        Cw_lo[dc], Cw_hi[dc] = _iv_contract_last4(
            P_lo[:, None, :, :, :], P_hi[:, None, :, :, :],
            W_lo[dc][None, :, None, None, :], W_hi[dc][None, :, None, None, :],
        )

    # Step 2: contract axis 3 (v) for db+dc <= 3 -> Cvw[(db, dc)] has shape (F, B, 4)
    Cvw_lo = {}
    Cvw_hi = {}
    for dc in range(4):
        for db in range(4 - dc):
            Cvw_lo[(db, dc)], Cvw_hi[(db, dc)] = _iv_contract_last4(
                Cw_lo[dc], Cw_hi[dc],
                V_lo[db][None, :, None, :], V_hi[db][None, :, None, :],
            )

    # Step 3: contract axis 2 (u) for da+db+dc <= 3 -> res[(da, db, dc)] has shape (F, B)
    res = {}
    for dc in range(4):
        for db in range(4 - dc):
            for da in range(4 - db - dc):
                lo, hi = _iv_contract_last4(
                    Cvw_lo[(db, dc)], Cvw_hi[(db, dc)],
                    U_lo[da][None, :, :], U_hi[da][None, :, :],
                )
                sc = idt_p[da] * idh_p[db] * ide_p[dc]
                res[(da, db, dc)] = Iv(lo, hi) * sc
    return res


def eval_all_poly2_derivs(P_lo, P_hi, U_lo, U_hi, V_lo, V_hi, idt_p, idh_p):
    """Factored evaluation of all partial derivatives (da, db) with da+db <= 3 for F=2 2D splines."""
    Cv_lo = [None] * 4
    Cv_hi = [None] * 4
    for db in range(4):
        Cv_lo[db], Cv_hi[db] = _iv_contract_last4(
            P_lo[:, None, :, :], P_hi[:, None, :, :],
            V_lo[db][None, :, None, :], V_hi[db][None, :, None, :],
        )
    res = {}
    for db in range(4):
        for da in range(4 - db):
            lo, hi = _iv_contract_last4(
                Cv_lo[db], Cv_hi[db],
                U_lo[da][None, :, :], U_hi[da][None, :, :],
            )
            sc = idt_p[da] * idh_p[db]
            res[(da, db)] = Iv(lo, hi) * sc
    return res


class RigorousCertificate:
    NAMES3 = ("q", "W", "Z", "S1", "G1", "G2")
    NAMES2 = ("S2", "p")

    def __init__(self, json_path, no_overhang=False):
        with open(json_path, "r") as f:
            raw = json.load(f)

        num, den = raw["lam"].split("/")
        self.lam_frac = Fraction(int(num), int(den))
        self.lam = frac_to_iv(self.lam_frac)
        self.inv_lam = frac_to_iv(Fraction(int(den), int(num)))
        self.K_frac = Fraction(int(den) ** 2, int(num) ** 2) - Fraction(int(num) ** 2, int(den) ** 2)
        self.K = frac_to_iv(self.K_frac)
        self.no_overhang = no_overhang
        self.scale_int = int(raw["scale"])
        self.kappa_frac = Fraction(int(raw["kappa"]), self.scale_int)

        self.kt_frac = [Fraction(v, 64) for v in raw["kt64"]]
        self.kh_frac = [Fraction(v, 64) for v in raw["kh64"]]
        self.ke_frac = [Fraction(v, 64) for v in raw["ke64"]]

        self.kt = np.array([float(v) for v in self.kt_frac], dtype=np.float64)
        self.kh = np.array([float(v) for v in self.kh_frac], dtype=np.float64)
        self.ke = np.array([float(v) for v in self.ke_frac], dtype=np.float64)

        self.nt_c = len(self.kt) - 1
        self.nh_c = len(self.kh) - 1
        self.ne_c = len(self.ke) - 1

        # Precompute inverse cell widths powers 0..3 as Iv
        self.idt_p = [[frac_to_iv((Fraction(1) / (self.kt_frac[it + 1] - self.kt_frac[it])) ** p) for p in range(4)] for it in range(self.nt_c)]
        self.idh_p = [[frac_to_iv((Fraction(1) / (self.kh_frac[ih + 1] - self.kh_frac[ih])) ** p) for p in range(4)] for ih in range(self.nh_c)]
        self.ide_p = [[frac_to_iv((Fraction(1) / (self.ke_frac[ie + 1] - self.ke_frac[ie])) ** p) for p in range(4)] for ie in range(self.ne_c)]

        Tt_frac = exact_bspline_cell_matrices(self.kt_frac)
        Th_frac = exact_bspline_cell_matrices(self.kh_frac)
        Te_frac = exact_bspline_cell_matrices(self.ke_frac)

        def mats_to_iv(ms):
            lo = np.zeros((len(ms), 4, 4), dtype=np.float64)
            hi = np.zeros((len(ms), 4, 4), dtype=np.float64)
            for s, M in enumerate(ms):
                for a in range(4):
                    for j in range(4):
                        ivv = frac_to_iv(M[a][j])
                        lo[s, a, j] = ivv.lo
                        hi[s, a, j] = ivv.hi
            return lo, hi

        Tt_lo, Tt_hi = mats_to_iv(Tt_frac)
        Th_lo, Th_hi = mats_to_iv(Th_frac)
        Te_lo, Te_hi = mats_to_iv(Te_frac)

        fraw = raw["f"]
        C_raw = {}
        for fk, pk in [("pi", "q"), ("W", "W"), ("X", "Z"), ("A", "S1"), ("G1", "G1"), ("G2", "G2")]:
            arr = np.array(fraw[fk], dtype=np.float64) / float(self.scale_int)
            last = arr[:, :, 4:5]
            sixth = last + float(self.kappa_frac) if fk == "W" else last
            C_raw[pk] = np.concatenate([arr, sixth], axis=2)
        for fk, pk in [("B", "S2"), ("p", "p")]:
            C_raw[pk] = np.array(fraw[fk], dtype=np.float64)[:, :, 0] / float(self.scale_int)

        assert np.all(C_raw["p"] >= 0.0), "p has negative coefficient!"
        self.C_p_raw = C_raw["p"]

        it0 = self.kt_frac.index(Fraction(0))
        ih0 = self.kh_frac.index(Fraction(0))
        ie0 = self.ke_frac.index(Fraction(0))
        self.it0, self.ih0, self.ie0 = it0, ih0, ie0

        def eval_origin_exact(fk):
            arr = fraw[fk]
            def get_c(i, j, k):
                if k < 5:
                    return Fraction(int(arr[i][j][k]), self.scale_int)
                val5 = Fraction(int(arr[i][j][4]), self.scale_int)
                return val5 + self.kappa_frac if fk == "W" else val5

            bt0 = [Tt_frac[it0][0][i] for i in range(4)]
            bt1 = [Tt_frac[it0][1][i] / (self.kt_frac[it0 + 1] - self.kt_frac[it0]) for i in range(4)]
            bh0 = [Th_frac[ih0][0][j] for j in range(4)]
            bh1 = [Th_frac[ih0][1][j] / (self.kh_frac[ih0 + 1] - self.kh_frac[ih0]) for j in range(4)]
            be0 = [Te_frac[ie0][0][k] for k in range(4)]
            be1 = [Te_frac[ie0][1][k] / (self.ke_frac[ie0 + 1] - self.ke_frac[ie0]) for k in range(4)]

            val = dt = dh = de = Fraction(0)
            for i in range(4):
                for j in range(4):
                    for k in range(4):
                        c = get_c(it0 + i, ih0 + j, ie0 + k)
                        val += c * bt0[i] * bh0[j] * be0[k]
                        dt += c * bt1[i] * bh0[j] * be0[k]
                        dh += c * bt0[i] * bh1[j] * be0[k]
                        de += c * bt0[i] * bh0[j] * be1[k]
            return val, dt, dh, de

        q0_f, _, _, _ = eval_origin_exact("pi")
        S1_0_f, _, _, _ = eval_origin_exact("A")
        W0_f, Wt0_f, _, We0_f = eval_origin_exact("W")
        _, _, Zh0_f, _ = eval_origin_exact("X")
        G2_0_f, _, _, _ = eval_origin_exact("G2")

        G2_shift_f = -G2_0_f + (Zh0_f - Wt0_f) / 2
        gamma_f = 2 * self.K_frac - Wt0_f

        self.q0 = frac_to_iv(q0_f)
        self.S1_0 = frac_to_iv(S1_0_f)
        self.G2_shift = frac_to_iv(G2_shift_f)
        self.gamma = frac_to_iv(gamma_f)

        # Stacked polynomial arrays per cell:
        # P3_stack_lo/hi: shape (nt_c, nh_c, ne_c, 6, 4, 4, 4)
        self.P3_lo = np.zeros((self.nt_c, self.nh_c, self.ne_c, 6, 4, 4, 4), dtype=np.float64)
        self.P3_hi = np.zeros((self.nt_c, self.nh_c, self.ne_c, 6, 4, 4, 4), dtype=np.float64)
        for fi, pk in enumerate(self.NAMES3):
            c = C_raw[pk]
            for it in range(self.nt_c):
                for ih in range(self.nh_c):
                    for ie in range(self.ne_c):
                        blk = c[it:it + 4, ih:ih + 4, ie:ie + 4]
                        mlo, mhi = iv_matmul_tensor3(
                            blk, blk, Tt_lo[it], Tt_hi[it], Th_lo[ih], Th_hi[ih], Te_lo[ie], Te_hi[ie]
                        )
                        if pk == "q":
                            c0 = Iv(mlo[0, 0, 0], mhi[0, 0, 0]) - self.q0
                            mlo[0, 0, 0], mhi[0, 0, 0] = c0.lo, c0.hi
                        elif pk == "S1":
                            c0 = Iv(mlo[0, 0, 0], mhi[0, 0, 0]) - self.S1_0
                            mlo[0, 0, 0], mhi[0, 0, 0] = c0.lo, c0.hi
                        elif pk == "G2":
                            c0 = Iv(mlo[0, 0, 0], mhi[0, 0, 0]) + self.G2_shift
                            mlo[0, 0, 0], mhi[0, 0, 0] = c0.lo, c0.hi
                        elif pk == "W":
                            e_start = self.ke_frac[ie]
                            de_cell = self.ke_frac[ie + 1] - e_start
                            shift0 = frac_to_iv(W0_f + e_start * We0_f)
                            shift1 = frac_to_iv(de_cell * We0_f)
                            c0 = Iv(mlo[0, 0, 0], mhi[0, 0, 0]) - shift0
                            c1 = Iv(mlo[0, 0, 1], mhi[0, 0, 1]) - shift1
                            mlo[0, 0, 0], mhi[0, 0, 0] = c0.lo, c0.hi
                            mlo[0, 0, 1], mhi[0, 0, 1] = c1.lo, c1.hi
                        self.P3_lo[it, ih, ie, fi] = mlo
                        self.P3_hi[it, ih, ie, fi] = mhi

        self.P2_lo = np.zeros((self.nt_c, self.nh_c, 2, 4, 4), dtype=np.float64)
        self.P2_hi = np.zeros((self.nt_c, self.nh_c, 2, 4, 4), dtype=np.float64)
        for fi, pk in enumerate(self.NAMES2):
            c = C_raw[pk]
            for it in range(self.nt_c):
                for ih in range(self.nh_c):
                    blk = c[it:it + 4, ih:ih + 4]
                    mlo, mhi = iv_matmul_tensor2(blk, blk, Tt_lo[it], Tt_hi[it], Th_lo[ih], Th_hi[ih])
                    self.P2_lo[it, ih, fi] = mlo
                    self.P2_hi[it, ih, fi] = mhi

    def eval_M_jet(
        self, it, ih, ie,
        tau: Iv, theta: Iv, e: Iv,
        clamp_t=False, clamp_h=False,
        t2_override=None, t_override=None,
        inv_t_iv=None, cos_override=None,
        row0_scale=None,
    ):
        B = tau.lo.shape[0]
        z = Iv(np.zeros(B), np.zeros(B))
        z_jet = Jet3(z, (z, z, z), (z, z, z, z, z, z))

        t0_c = frac_to_iv(self.kt_frac[it])
        idt = self.idt_p[it][1]
        h0_c = frac_to_iv(self.kh_frac[ih])
        idh = self.idh_p[ih][1]
        e0_c = frac_to_iv(self.ke_frac[ie])
        ide = self.ide_p[ie][1]

        u = Iv(np.maximum(0.0, ((tau - t0_c) * idt).lo), np.minimum(1.0, ((tau - t0_c) * idt).hi))
        v = Iv(np.maximum(0.0, ((theta - h0_c) * idh).lo), np.minimum(1.0, ((theta - h0_c) * idh).hi))
        w = Iv(np.maximum(0.0, ((e - e0_c) * ide).lo), np.minimum(1.0, ((e - e0_c) * ide).hi))

        U_lo, U_hi = make_basis_1d(u)
        V_lo, V_hi = make_basis_1d(v)
        W_lo, W_hi = make_basis_1d(w)

        D3 = eval_all_poly3_derivs(
            self.P3_lo[it, ih, ie], self.P3_hi[it, ih, ie],
            U_lo, U_hi, V_lo, V_hi, W_lo, W_hi,
            self.idt_p[it], self.idh_p[ih], self.ide_p[ie],
        )
        D2 = eval_all_poly2_derivs(
            self.P2_lo[it, ih], self.P2_hi[it, ih],
            U_lo, U_hi, V_lo, V_hi,
            self.idt_p[it], self.idh_p[ih],
        )

        act0 = not clamp_t
        act1 = not clamp_h

        def get3(fi, da, db, dc):
            d = D3.get((da, db, dc))
            if d is None:
                return z
            return Iv(d.lo[fi], d.hi[fi])

        def j3(fi, da, db, dc):
            f = get3(fi, da, db, dc)
            g0 = get3(fi, da + 1, db, dc) if act0 else z
            g1 = get3(fi, da, db + 1, dc) if act1 else z
            g2 = get3(fi, da, db, dc + 1)
            h00 = get3(fi, da + 2, db, dc) if act0 else z
            h01 = get3(fi, da + 1, db + 1, dc) if (act0 and act1) else z
            h02 = get3(fi, da + 1, db, dc + 1) if act0 else z
            h11 = get3(fi, da, db + 2, dc) if act1 else z
            h12 = get3(fi, da, db + 1, dc + 1) if act1 else z
            h22 = get3(fi, da, db, dc + 2)
            return Jet3(f, (g0, g1, g2), (h00, h01, h02, h11, h12, h22))

        def get2(fi, da, db):
            d = D2.get((da, db))
            if d is None:
                return z
            return Iv(d.lo[fi], d.hi[fi])

        def j2(fi, da, db):
            f = get2(fi, da, db)
            g0 = get2(fi, da + 1, db) if act0 else z
            g1 = get2(fi, da, db + 1) if act1 else z
            h00 = get2(fi, da + 2, db) if act0 else z
            h01 = get2(fi, da + 1, db + 1) if (act0 and act1) else z
            h11 = get2(fi, da, db + 2) if act1 else z
            return Jet3(f, (g0, g1, z), (h00, h01, z, h11, z, z))

        # Indices in NAMES3 = ("q", "W", "Z", "S1", "G1", "G2")
        q = j3(0, 0, 0, 0)
        W = j3(1, 0, 0, 0)
        Wt = z_jet if clamp_t else j3(1, 1, 0, 0)
        Wh = z_jet if clamp_h else j3(1, 0, 1, 0)
        We = j3(1, 0, 0, 1)

        Zt = z_jet if clamp_t else j3(2, 1, 0, 0)
        Zh = z_jet if clamp_h else j3(2, 0, 1, 0)
        Ze = j3(2, 0, 0, 1)

        S1 = j3(3, 0, 0, 0)
        S1t = z_jet if clamp_t else j3(3, 1, 0, 0)
        S1h = z_jet if clamp_h else j3(3, 0, 1, 0)
        S1e = j3(3, 0, 0, 1)

        G1 = j3(4, 0, 0, 0)
        G1h = z_jet if clamp_h else j3(4, 0, 1, 0)
        G1e = j3(4, 0, 0, 1)

        G2 = j3(5, 0, 0, 0)
        G2t = z_jet if clamp_t else j3(5, 1, 0, 0)
        G2e = j3(5, 0, 0, 1)

        S2 = j2(0, 0, 0)
        S2t = z_jet if clamp_t else j2(0, 1, 0)
        S2h = z_jet if clamp_h else j2(0, 0, 1)
        p = j2(1, 0, 0)

        e_jet = Jet3.var(e, 2)
        if cos_override is None:
            ct = jet_cos(Jet3.var(theta, 1)) if act1 else Jet3.const(iv_cos(theta), B)
        else:
            ct = Jet3.const(Iv.ensure(cos_override), B)

        p00 = -(p * ct.sqr()) if self.no_overhang else (-3.0 * p)
        p02 = z_jet if self.no_overhang else (-2.0 * p)

        if inv_t_iv is not None:
            s_jet = Jet3.var(inv_t_iv, 0)
            s2 = s_jet.sqr()
            m00 = (q - self.K) * (1.0 - s2) + (ct * s_jet - s2) * self.gamma + ((W - e_jet * We) + p00) * s2
            s0 = s_jet
        elif t2_override is not None:
            m00 = (q - self.K) * (t2_override - 1.0) + (ct * t_override - 1.0) * self.gamma + (W - e_jet * We) + p00
            s0 = Jet3.const(Iv(1.0), B)
        else:
            tau_jet = Jet3.var(tau, 0)
            t_jet = jet_exp(tau_jet)
            t2 = t_jet.sqr()
            m00 = (q - self.K) * (t2 - 1.0) + (t_jet * ct - 1.0) * self.gamma + (W - e_jet * We) + p00
            s0 = Jet3.const(Iv(1.0), B)

        if row0_scale is not None:
            inv_sc = Iv(dn(1.0 / row0_scale), up(1.0 / row0_scale))
            m00 = m00 * inv_sc.sqr()
            s0 = s0 * inv_sc

        entries = {}
        entries[(0, 0)] = m00
        entries[(0, 1)] = 0.5 * s0 * (Wh + Zt - 2.0 * G1 + e_jet * G1e)
        entries[(0, 2)] = 0.5 * s0 * (-Wt + Zh - 2.0 * G2 + e_jet * G2e + p02)
        entries[(0, 3)] = 0.5 * s0 * (-q * self.lam - S1 + e_jet * S1e)
        entries[(0, 4)] = z_jet
        entries[(0, 5)] = 0.5 * s0 * (Ze - S2)
        entries[(0, 6)] = 0.5 * s0 * (-q * self.inv_lam + We)

        vv = p + G2t - G1h
        entries[(1, 1)] = vv
        entries[(1, 2)] = z_jet
        entries[(2, 2)] = vv

        entries[(1, 3)] = -0.5 * S1h
        entries[(1, 4)] = 0.5 * S1t
        entries[(1, 5)] = 0.5 * (-S2h + G2e)
        entries[(1, 6)] = 0.5 * (S2t - G1e)

        entries[(2, 3)] = 0.5 * S1t
        entries[(2, 4)] = 0.5 * S1h
        entries[(2, 5)] = 0.5 * (S2t - G1e)
        entries[(2, 6)] = 0.5 * (S2h - G2e)

        one_j = Jet3.const(Iv(1.0), B)
        entries[(3, 3)] = one_j
        entries[(4, 4)] = one_j
        entries[(5, 5)] = one_j
        entries[(6, 6)] = one_j
        qS1e = 0.5 * (q + S1e)
        entries[(3, 6)] = -qS1e
        entries[(4, 5)] = qS1e
        for p_idx in ((3, 4), (3, 5), (4, 6), (5, 6)):
            entries[p_idx] = z_jet
        return entries

    def check_boxes_taylor1(self, boxes_3d, active_axes, eval_jet_fn):
        B = len(boxes_3d)
        c0 = 0.5 * (boxes_3d[:, 0] + boxes_3d[:, 1])
        c1 = 0.5 * (boxes_3d[:, 2] + boxes_3d[:, 3])
        c2 = 0.5 * (boxes_3d[:, 4] + boxes_3d[:, 5])
        r0 = np.maximum(up(boxes_3d[:, 1] - c0), up(c0 - boxes_3d[:, 0]))
        r1 = np.maximum(up(boxes_3d[:, 3] - c1), up(c1 - boxes_3d[:, 2]))
        r2 = np.maximum(up(boxes_3d[:, 5] - c2), up(c2 - boxes_3d[:, 4]))
        rs = (r0, r1, r2)

        jet_c = eval_jet_fn(Iv(c0, c0), Iv(c1, c1), Iv(c2, c2))
        jet_b = eval_jet_fn(
            Iv(boxes_3d[:, 0], boxes_3d[:, 1]),
            Iv(boxes_3d[:, 2], boxes_3d[:, 3]),
            Iv(boxes_3d[:, 4], boxes_3d[:, 5]),
        )

        Mc_lo = np.zeros((B, 7, 7), dtype=np.float64)
        Mc_hi = np.zeros((B, 7, 7), dtype=np.float64)
        Gk_lo = {k: np.zeros((B, 7, 7), dtype=np.float64) for k in active_axes}
        Gk_hi = {k: np.zeros((B, 7, 7), dtype=np.float64) for k in active_axes}
        E = np.zeros((B, 7, 7), dtype=np.float64)

        pairs = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
        for (i, j), jc in jet_c.items():
            Mc_lo[:, i, j] = jc.f.lo
            Mc_hi[:, i, j] = jc.f.hi
            if i != j:
                Mc_lo[:, j, i] = jc.f.lo
                Mc_hi[:, j, i] = jc.f.hi
            for k in active_axes:
                Gk_lo[k][:, i, j] = jc.g[k].lo
                Gk_hi[k][:, i, j] = jc.g[k].hi
                if i != j:
                    Gk_lo[k][:, j, i] = jc.g[k].lo
                    Gk_hi[k][:, j, i] = jc.g[k].hi

            jb = jet_b[(i, j)]
            rem = np.zeros(B, dtype=np.float64)
            for idx_p, (a, b) in enumerate(pairs):
                if (a in active_axes) and (b in active_axes):
                    factor = 0.5 if a == b else 1.0
                    hmax = jb.h[idx_p].abs_max()
                    term = up(up(factor * hmax) * up(rs[a] * rs[b]))
                    rem = up(rem + term)
            E[:, i, j] = rem
            if i != j:
                E[:, j, i] = rem

        # Fast center pre-filter: if M(c) +/- E fails, no point testing 2^d corners
        ok_all = interval_ldlt_pd(dn(Mc_lo - E), up(Mc_hi + E))
        if not np.any(ok_all):
            return ok_all

        n_act = len(active_axes)
        for mask in range(1 << n_act):
            if not np.any(ok_all):
                return ok_all
            idx = np.where(ok_all)[0]
            A_lo = Mc_lo[idx].copy()
            A_hi = Mc_hi[idx].copy()
            for bit, k in enumerate(active_axes):
                sign = 1.0 if (mask & (1 << bit)) else -1.0
                rk = rs[k][idx][:, None, None]
                if sign > 0:
                    t_lo = dn(Gk_lo[k][idx] * rk)
                    t_hi = up(Gk_hi[k][idx] * rk)
                else:
                    t_lo = dn(-Gk_hi[k][idx] * rk)
                    t_hi = up(-Gk_lo[k][idx] * rk)
                A_lo = dn(A_lo + t_lo)
                A_hi = up(A_hi + t_hi)
            A_lo = dn(A_lo - E[idx])
            A_hi = up(A_hi + E[idx])
            ok_all[idx] = interval_ldlt_pd(A_lo, A_hi)
        return ok_all

    def _subdivide_and_verify(self, boxes_3d, active_axes, eval_jet_fn, max_depth=26, batch_size=2048):
        queue = boxes_3d
        total_checked = 0
        max_d_used = 0
        for depth in range(max_depth + 1):
            if len(queue) == 0:
                return True, total_checked, max_d_used
            max_d_used = depth
            failed_list = []
            for start in range(0, len(queue), batch_size):
                chunk = queue[start:start + batch_size]
                ok = self.check_boxes_taylor1(chunk, active_axes, eval_jet_fn)
                total_checked += len(chunk)
                if not np.all(ok):
                    failed_list.append(chunk[~ok])
            if not failed_list:
                return True, total_checked, max_d_used
            failed = np.concatenate(failed_list, axis=0)
            if depth == max_depth:
                return False, total_checked, max_d_used
            widths = np.column_stack([failed[:, 2 * ax + 1] - failed[:, 2 * ax] for ax in active_axes])
            best_pos = np.argmax(widths, axis=1)
            b1 = failed.copy()
            b2 = failed.copy()
            for pos, ax in enumerate(active_axes):
                m = best_pos == pos
                if np.any(m):
                    mid = 0.5 * (failed[m, 2 * ax] + failed[m, 2 * ax + 1])
                    b1[m, 2 * ax + 1] = mid
                    b2[m, 2 * ax] = mid
            queue = np.concatenate([b1, b2], axis=0)
        return False, total_checked, max_d_used

    def verify_region2_origin(self, eps=2.0 ** -16):
        octants = [
            (self.it0 - 1, self.ih0, self.ie0 - 1, (-eps, 0.0), (0.0, eps), (-eps, 0.0)),
            (self.it0 - 1, self.ih0, self.ie0,     (-eps, 0.0), (0.0, eps), (0.0, eps)),
            (self.it0,     self.ih0, self.ie0 - 1, (0.0, eps),  (0.0, eps), (-eps, 0.0)),
            (self.it0,     self.ih0, self.ie0,     (0.0, eps),  (0.0, eps), (0.0, eps)),
        ]
        all_ok = True
        info = []
        for it, ih, ie, (tlo, thi), (hlo, hhi), (elo, ehi) in octants:
            assert np.all(self.C_p_raw[it:it + 4, ih:ih + 4] == 0.0), "p != 0 near origin!"
            tau = Iv(np.array([tlo]), np.array([thi]))
            theta = Iv(np.array([hlo]), np.array([hhi]))
            e = Iv(np.array([elo]), np.array([ehi]))
            jets = self.eval_M_jet(it, ih, ie, tau, theta, e)

            H_lo = np.zeros((1, 9, 9), dtype=np.float64)
            H_hi = np.zeros((1, 9, 9), dtype=np.float64)

            def setH(i, j, val: Iv):
                H_lo[0, i, j] = val.lo[0]
                H_hi[0, i, j] = val.hi[0]
                if i != j:
                    H_lo[0, j, i] = val.lo[0]
                    H_hi[0, j, i] = val.hi[0]

            m00_h = jets[(0, 0)].h
            setH(0, 0, 0.5 * m00_h[0])
            setH(0, 1, 0.5 * m00_h[1])
            setH(0, 2, 0.5 * m00_h[2])
            setH(1, 1, 0.5 * m00_h[3])
            setH(1, 2, 0.5 * m00_h[4])
            setH(2, 2, 0.5 * m00_h[5])

            for j in range(1, 7):
                gj = jets[(0, j)].g
                for a in range(3):
                    setH(a, 2 + j, gj[a])

            for i in range(1, 7):
                for j in range(i, 7):
                    setH(2 + i, 2 + j, jets[(i, j)].f)

            ok = bool(interval_ldlt_pd(H_lo, H_hi)[0])
            all_ok = all_ok and ok
            ev = float(np.linalg.eigvalsh(0.5 * (H_lo[0] + H_hi[0]))[0])
            info.append((ok, ev))
        return all_ok, info

    def verify_all(self, name):
        print("=" * 72, flush=True)
        print(f"PART 3A RIGOROUS VERIFICATION: {name} (lambda = {self.lam_frac})", flush=True)
        print("=" * 72, flush=True)
        t_start = time.time()
        e_lo_dom = -float(self.lam.hi)
        h_max_dom = 101.0 / 64.0 if self.no_overhang else 4.0
        eps0 = 2.0 ** -16

        results = {}

        # --- Region (2): Origin cube ---
        t0 = time.time()
        ok2, info2 = self.verify_region2_origin(eps=eps0)
        print(f"  [Region 2: Origin cube |x| <= {eps0:.6g}] {'PASS' if ok2 else 'FAIL'} ({time.time()-t0:.2f}s)", flush=True)
        for idx, (ok_o, ev_o) in enumerate(info2):
            print(f"    octant {idx}: {'PASS' if ok_o else 'FAIL'} (mid min-eig ~ {ev_o:.5e})", flush=True)
        results["Region 2"] = ok2

        # --- Region (3): tau <= -3 ---
        # For t in [0, a] (a = exp(-3)), (t^2, t) lies in the convex hull of
        # the 3 vertices (0, 0), (a^2, a), (0, a/2). M is affine in (t^2, t) at fixed (theta, e).
        t0 = time.time()
        em3 = iv_exp(Iv(np.array([-3.0])))
        em3_hi = float(em3.hi[0])
        em6_hi = float(up(em3_hi * em3_hi))
        tri3 = [(0.0, 0.0), (em6_hi, em3_hi), (0.0, float(up(0.5 * em3_hi)))]
        ok3 = True
        boxes3 = 0
        for ih in range(self.nh_c):
            h_a, h_b = self.kh[ih], self.kh[ih + 1]
            if h_b <= 0.0 or h_a >= h_max_dom:
                continue
            h_a_use, h_b_use = max(h_a, 0.0), min(h_b, h_max_dom)
            for ie in range(self.ne_c):
                e_a, e_b = self.ke[ie], self.ke[ie + 1]
                if e_b <= e_lo_dom:
                    continue
                e_a_use, e_b_use = max(e_a, e_lo_dom), e_b
                for (u_t2, u_t) in tri3:
                    init_b = np.array([[-3.0, -3.0, h_a_use, h_b_use, e_a_use, e_b_use]], dtype=np.float64)
                    def make_ev3(ih_=ih, ie_=ie, ut2_=u_t2, ut_=u_t):
                        def ev(tau, theta, e):
                            B = len(tau.lo)
                            return self.eval_M_jet(
                                0, ih_, ie_, tau, theta, e, clamp_t=True,
                                t2_override=Iv(np.full(B, ut2_)), t_override=Iv(np.full(B, ut_)),
                            )
                        return ev
                    ok_c, n_c, _ = self._subdivide_and_verify(init_b, (1, 2), make_ev3(), max_depth=22)
                    boxes3 += n_c
                    if not ok_c:
                        ok3 = False
                        break
                if not ok3:
                    break
            if not ok3:
                break
        print(f"  [Region 3: tau <= -3] {'PASS' if ok3 else 'FAIL'} ({boxes3} boxes, {time.time()-t0:.2f}s)", flush=True)
        results["Region 3"] = ok3

        # --- Region (4): tau >= 51/32 ---
        t0 = time.time()
        tau_max = float(self.kt[-1])
        s_max = float(iv_exp(Iv(np.array([-tau_max]))).hi[0])
        ok4 = True
        boxes4 = 0
        for ih in range(self.nh_c):
            h_a, h_b = self.kh[ih], self.kh[ih + 1]
            if h_b <= 0.0 or h_a >= h_max_dom:
                continue
            h_a_use, h_b_use = max(h_a, 0.0), min(h_b, h_max_dom)
            for ie in range(self.ne_c):
                e_a, e_b = self.ke[ie], self.ke[ie + 1]
                if e_b <= e_lo_dom:
                    continue
                e_a_use, e_b_use = max(e_a, e_lo_dom), e_b
                init_b = np.array([[0.0, s_max, h_a_use, h_b_use, e_a_use, e_b_use]], dtype=np.float64)
                def make_ev4(ih_=ih, ie_=ie):
                    def ev(s_iv, theta, e):
                        B = len(s_iv.lo)
                        tau = Iv(np.full(B, tau_max))
                        return self.eval_M_jet(self.nt_c - 1, ih_, ie_, tau, theta, e, clamp_t=True, inv_t_iv=s_iv)
                    return ev
                ok_c, n_c, _ = self._subdivide_and_verify(init_b, (0, 1, 2), make_ev4(), max_depth=22)
                boxes4 += n_c
                if not ok_c:
                    ok4 = False
                    break
            if not ok4:
                break
        print(f"  [Region 4: tau >= 51/32] {'PASS' if ok4 else 'FAIL'} ({boxes4} boxes, {time.time()-t0:.2f}s)", flush=True)
        results["Region 4"] = ok4

        if not self.no_overhang:
            # --- Region (5): |theta| >= 4, box tau ---
            t0 = time.time()
            ok5 = True
            boxes5 = 0
            for it in range(self.nt_c):
                t_a, t_b = self.kt[it], self.kt[it + 1]
                for ie in range(self.ne_c):
                    e_a, e_b = self.ke[ie], self.ke[ie + 1]
                    if e_b <= e_lo_dom:
                        continue
                    e_a_use, e_b_use = max(e_a, e_lo_dom), e_b
                    for c_end in (-1.0, 1.0):
                        init_b = np.array([[t_a, t_b, 4.0, 4.0, e_a_use, e_b_use]], dtype=np.float64)
                        def make_ev5(it_=it, ie_=ie, ce_=c_end):
                            def ev(tau, theta, e):
                                B = len(tau.lo)
                                return self.eval_M_jet(
                                    it_, self.nh_c - 1, ie_, tau, theta, e,
                                    clamp_h=True, cos_override=np.full(B, ce_),
                                )
                            return ev
                        ok_c, n_c, _ = self._subdivide_and_verify(init_b, (0, 2), make_ev5(), max_depth=22)
                        boxes5 += n_c
                        if not ok_c:
                            ok5 = False
                            break
                    if not ok5:
                        break
                if not ok5:
                    break
            print(f"  [Region 5: |theta| >= 4, box tau] {'PASS' if ok5 else 'FAIL'} ({boxes5} boxes, {time.time()-t0:.2f}s)", flush=True)
            results["Region 5"] = ok5

            # --- Region (6): Corners |theta| >= 4 ---
            t0 = time.time()
            ok6 = True
            boxes6 = 0
            for ie in range(self.ne_c):
                e_a, e_b = self.ke[ie], self.ke[ie + 1]
                if e_b <= e_lo_dom:
                    continue
                e_a_use, e_b_use = max(e_a, e_lo_dom), e_b
                for (u_t2, u_t) in tri3:
                    for c_end in (-1.0, 1.0):
                        init_b = np.array([[-3.0, -3.0, 4.0, 4.0, e_a_use, e_b_use]], dtype=np.float64)
                        def make_ev6a(ie_=ie, ut2_=u_t2, ut_=u_t, ce_=c_end):
                            def ev(tau, theta, e):
                                B = len(e.lo)
                                return self.eval_M_jet(
                                    0, self.nh_c - 1, ie_, tau, theta, e,
                                    clamp_t=True, clamp_h=True,
                                    t2_override=Iv(np.full(B, ut2_)), t_override=Iv(np.full(B, ut_)),
                                    cos_override=np.full(B, ce_),
                                )
                            return ev
                        ok_c, n_c, _ = self._subdivide_and_verify(init_b, (2,), make_ev6a(), max_depth=18)
                        boxes6 += n_c
                        ok6 = ok6 and ok_c

                for c_end in (-1.0, 1.0):
                    init_b = np.array([[0.0, s_max, 4.0, 4.0, e_a_use, e_b_use]], dtype=np.float64)
                    def make_ev6b(ie_=ie, ce_=c_end):
                        def ev(s_iv, theta, e):
                            B = len(s_iv.lo)
                            tau = Iv(np.full(B, tau_max))
                            return self.eval_M_jet(
                                self.nt_c - 1, self.nh_c - 1, ie_, tau, theta, e,
                                clamp_t=True, clamp_h=True, inv_t_iv=s_iv, cos_override=np.full(B, ce_),
                            )
                        return ev
                    ok_c, n_c, _ = self._subdivide_and_verify(init_b, (0, 2), make_ev6b(), max_depth=18)
                    boxes6 += n_c
                    ok6 = ok6 and ok_c

            print(f"  [Region 6: Corners |theta| >= 4] {'PASS' if ok6 else 'FAIL'} ({boxes6} boxes, {time.time()-t0:.2f}s)", flush=True)
            results["Region 6"] = ok6

        # --- Region (1): Box minus origin cube ---
        t0 = time.time()
        ok1 = True
        boxes1 = 0
        for it in range(self.nt_c):
            t_a, t_b = self.kt[it], self.kt[it + 1]
            for ih in range(self.nh_c):
                h_a, h_b = self.kh[ih], self.kh[ih + 1]
                if h_b <= 0.0 or h_a >= h_max_dom:
                    continue
                h_a_use, h_b_use = max(h_a, 0.0), min(h_b, h_max_dom)
                for ie in range(self.ne_c):
                    e_a, e_b = self.ke[ie], self.ke[ie + 1]
                    if e_b <= e_lo_dom:
                        continue
                    e_a_use, e_b_use = max(e_a, e_lo_dom), e_b

                    touches_origin = (
                        (t_a < eps0 and t_b > -eps0)
                        and (h_a_use < eps0 and h_b_use > 0.0)
                        and (e_a_use < eps0 and e_b_use > -eps0)
                    )
                    if not touches_origin:
                        init_boxes = np.array([[t_a, t_b, h_a_use, h_b_use, e_a_use, e_b_use]], dtype=np.float64)
                    else:
                        def dyadic_cuts(a, b, eps):
                            pts = [a, b]
                            if a >= 0.0:
                                v = eps
                                while v < b:
                                    if v > a:
                                        pts.append(v)
                                    v *= 2.0
                            else:
                                v = -eps
                                while v > a:
                                    if v < b:
                                        pts.append(v)
                                    v *= 2.0
                            return sorted(set(pts))

                        tc = dyadic_cuts(t_a, t_b, eps0)
                        hc = dyadic_cuts(h_a_use, h_b_use, eps0)
                        ec = dyadic_cuts(e_a_use, e_b_use, eps0)
                        blist = []
                        for i in range(len(tc) - 1):
                            for j in range(len(hc) - 1):
                                for k in range(len(ec) - 1):
                                    if (tc[i] >= -eps0 and tc[i + 1] <= eps0
                                            and hc[j] >= 0.0 and hc[j + 1] <= eps0
                                            and ec[k] >= -eps0 and ec[k + 1] <= eps0):
                                        continue
                                    blist.append([tc[i], tc[i + 1], hc[j], hc[j + 1], ec[k], ec[k + 1]])
                        init_boxes = np.array(blist, dtype=np.float64)

                    def make_ev1(it_=it, ih_=ih, ie_=ie):
                        def ev(tau, theta, e):
                            ct = tau.mid()
                            ch_m = theta.mid()
                            ce = e.mid()
                            sc = np.minimum(1.0, np.maximum(np.maximum(np.abs(ct), np.abs(ch_m)), np.abs(ce)))
                            sc = np.maximum(sc, eps0)
                            return self.eval_M_jet(it_, ih_, ie_, tau, theta, e, row0_scale=sc)
                        return ev

                    ok_c, n_c, _ = self._subdivide_and_verify(init_boxes, (0, 1, 2), make_ev1(), max_depth=26)
                    boxes1 += n_c
                    if not ok_c:
                        ok1 = False
                        print(f"    FAIL in Region 1 cell ({it},{ih},{ie})!", flush=True)
                        break
                if not ok1:
                    break
            if not ok1:
                break
        print(f"  [Region 1: Box minus origin] {'PASS' if ok1 else 'FAIL'} ({boxes1} boxes, {time.time()-t0:.2f}s)", flush=True)
        results["Region 1"] = ok1

        all_passed = all(results.values())
        print(f"==> OVERALL {name}: {'RIGOROUSLY VERIFIED' if all_passed else 'FAILED'} in {time.time()-t_start:.2f}s\n", flush=True)
        return all_passed, results


if __name__ == "__main__":
    rc76 = RigorousCertificate(DATA_DIR / "certificate_076.json", no_overhang=False)
    rc76.verify_all("Theorem 9 (general, lambda = 0.76)")

    rc69 = RigorousCertificate(DATA_DIR / "certificate_069_no_overhang.json", no_overhang=True)
    rc69.verify_all("Proposition 11 (no overhang, lambda = 0.69)")
