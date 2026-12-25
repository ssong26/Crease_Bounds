"""
Part 1: Independent floating-point verification of Theorem 9 (lambda = 0.76)
and Proposition 11 (lambda = 0.69, no overhang).

Builds the 7x7 matrix of Q directly from (divj) and (Qform) in crease_bounds.tex,
evaluates its smallest eigenvalue on dense grids across all regions (inside the box,
outside the box, large e, e close to -lambda, and a scaled neighbourhood of the origin),
and actively searches for negative eigenvalues by local minimization from many starting points.
"""

import json
import math
import time
from pathlib import Path
import numpy as np


DATA_DIR = Path(__file__).resolve().parent.parent / "crease_numerics"


def clamped_cubic_knots(nodes):
    """Build clamped cubic B-spline knot vector from interior+endpoint nodes."""
    nodes = np.asarray(nodes, dtype=np.float64)
    return np.concatenate([[nodes[0]] * 3, nodes, [nodes[-1]] * 3])


def eval_bspline_local(knots, nodes, x):
    """
    Fast local cubic B-spline evaluation: for each x[n], finds cell index s
    (0 <= s <= len(nodes)-2) and computes the 4 nonzero basis values B4[n, 0..3]
    and derivatives dB4[n, 0..3] corresponding to basis indices s, s+1, s+2, s+3.
    """
    x = np.asarray(x, dtype=np.float64)
    n_cells = len(nodes) - 1
    s = np.searchsorted(nodes, x, side="right") - 1
    s = np.clip(s, 0, n_cells - 1)
    # In clamped knot vector [t0,t0,t0, t0, t1, ..., tn-1, tn-1,tn-1,tn-1],
    # cell s corresponds to knot span [knots[s+3], knots[s+4]]
    idx = s + 3
    t = knots

    # Cox-de Boor local algorithm (de Boor / Piegl-Tiller)
    # Degree 0: N0 = [1]
    # Degree 1: N1 (2 values)
    d1_r = t[idx + 1] - x
    d1_l = x - t[idx]
    denom1 = t[idx + 1] - t[idx]
    b1_0 = d1_r / denom1
    b1_1 = d1_l / denom1

    # Degree 2: N2 (3 values)
    # basis idx-2: (t[idx+1]-x)/(t[idx+1]-t[idx-1]) * b1_0
    # basis idx-1: (x-t[idx-1])/(t[idx+1]-t[idx-1]) * b1_0 + (t[idx+2]-x)/(t[idx+2]-t[idx]) * b1_1
    # basis idx:   (x-t[idx])/(t[idx+2]-t[idx]) * b1_1
    w2_0 = b1_0 / (t[idx + 1] - t[idx - 1])
    w2_1 = b1_1 / (t[idx + 2] - t[idx])
    b2_0 = (t[idx + 1] - x) * w2_0
    b2_1 = (x - t[idx - 1]) * w2_0 + (t[idx + 2] - x) * w2_1
    b2_2 = (x - t[idx]) * w2_1

    # Degree 3: N3 (4 values)
    w3_0 = b2_0 / (t[idx + 1] - t[idx - 2])
    w3_1 = b2_1 / (t[idx + 2] - t[idx - 1])
    w3_2 = b2_2 / (t[idx + 3] - t[idx])

    b3_0 = (t[idx + 1] - x) * w3_0
    b3_1 = (x - t[idx - 2]) * w3_0 + (t[idx + 2] - x) * w3_1
    b3_2 = (x - t[idx - 1]) * w3_1 + (t[idx + 3] - x) * w3_2
    b3_3 = (x - t[idx]) * w3_2

    # Derivatives of degree 3:
    db3_0 = -3.0 * w3_0
    db3_1 = 3.0 * (w3_0 - w3_1)
    db3_2 = 3.0 * (w3_1 - w3_2)
    db3_3 = 3.0 * w3_2

    B4 = np.stack([b3_0, b3_1, b3_2, b3_3], axis=1)
    dB4 = np.stack([db3_0, db3_1, db3_2, db3_3], axis=1)
    return s, B4, dB4


class Certificate:
    def __init__(self, json_path, no_overhang=False):
        with open(json_path, "r") as f:
            raw = json.load(f)

        num, den = raw["lam"].split("/")
        self.lam = int(num) / int(den)
        self.lam_str = raw["lam"]
        self.no_overhang = no_overhang
        self.K = self.lam ** (-2) - self.lam ** 2
        self.scale = float(raw["scale"])
        self.kappa = raw["kappa"] / self.scale

        self.kt = np.array(raw["kt64"], dtype=np.float64) / 64.0
        self.kh = np.array(raw["kh64"], dtype=np.float64) / 64.0
        self.ke = np.array(raw["ke64"], dtype=np.float64) / 64.0

        self.knots_t = clamped_cubic_knots(self.kt)
        self.knots_h = clamped_cubic_knots(self.kh)
        self.knots_e = clamped_cubic_knots(self.ke)

        # Build full 16 x 17 x 6 (or 16 x 17) coefficient arrays
        # Mapping: pi->q, W->W, X->Z, A->S1, B->S2, G1->G1, G2->G2, p->p
        fraw = raw["f"]
        self.C = {}
        for file_key, paper_key in [
            ("pi", "q"),
            ("W", "W"),
            ("X", "Z"),
            ("A", "S1"),
            ("G1", "G1"),
            ("G2", "G2"),
        ]:
            arr = np.array(fraw[file_key], dtype=np.float64) / self.scale  # (16, 17, 5)
            last = arr[:, :, 4:5]
            if file_key == "W":
                sixth = last + self.kappa
            else:
                sixth = last
            self.C[paper_key] = np.concatenate([arr, sixth], axis=2)  # (16, 17, 6)

        for file_key, paper_key in [("B", "S2"), ("p", "p")]:
            arr = np.array(fraw[file_key], dtype=np.float64) / self.scale  # (16, 17, 1)
            self.C[paper_key] = arr[:, :, 0]  # (16, 17)

        # Pre-slice into cell blocks for O(1) fast evaluation:
        # C_cells3[k] has shape (nt_cells, nh_cells, ne_cells, 4, 4, 4)
        nt_c = len(self.kt) - 1
        nh_c = len(self.kh) - 1
        ne_c = len(self.ke) - 1
        self.C_cells3 = {}
        for k in ["q", "W", "Z", "S1", "G1", "G2"]:
            c = self.C[k]
            blk = np.empty((nt_c, nh_c, ne_c, 4, 4, 4), dtype=np.float64)
            for it in range(nt_c):
                for ih in range(nh_c):
                    for ie in range(ne_c):
                        blk[it, ih, ie] = c[it:it + 4, ih:ih + 4, ie:ie + 4]
            self.C_cells3[k] = blk
        self.C_cells2 = {}
        for k in ["S2", "p"]:
            c = self.C[k]
            blk = np.empty((nt_c, nh_c, 4, 4), dtype=np.float64)
            for it in range(nt_c):
                for ih in range(nh_c):
                    blk[it, ih] = c[it:it + 4, ih:ih + 4]
            self.C_cells2[k] = blk

        # Normalization at (0, 0, 0)
        vals0 = self._eval_raw_single(0.0, 0.0, 0.0)
        self.q0 = vals0["q"][0]
        self.S1_0 = vals0["S1"][0]
        self.W0 = vals0["W"][0]
        self.We0 = vals0["W"][3]
        self.Wt0 = vals0["W"][1]
        self.Zh0 = vals0["Z"][2]
        self.G2_0 = vals0["G2"][0]

        self.G2_shift = -self.G2_0 + 0.5 * (self.Zh0 - self.Wt0)
        self.gamma = 2.0 * self.K - self.Wt0

        # Slope of W for e >= 3: dW~/de at e=3 is 3/(ke[-1]-ke[-2]) * kappa, minus We0
        self.W_slope_e3 = 3.0 / (self.ke[-1] - self.ke[-2]) * self.kappa - self.We0

    def _eval_raw_single(self, tau, theta, e):
        """Evaluate raw (unnormalized) splines and their partials at a single point in the box."""
        st, Bt, dBt = eval_bspline_local(self.knots_t, self.kt, np.array([tau]))
        sh, Bh, dBh = eval_bspline_local(self.knots_h, self.kh, np.array([theta]))
        se, Be, dBe = eval_bspline_local(self.knots_e, self.ke, np.array([e]))
        it, ih, ie = int(st[0]), int(sh[0]), int(se[0])
        bt, dbt = Bt[0], dBt[0]
        bh, dbh = Bh[0], dBh[0]
        be, dbe = Be[0], dBe[0]
        out = {}
        for k in ["q", "W", "Z", "S1", "G1", "G2"]:
            c = self.C_cells3[k][it, ih, ie]
            ce = np.tensordot(c, be, axes=([2], [0]))
            cde = np.tensordot(c, dbe, axes=([2], [0]))
            val = float(bt @ ce @ bh)
            dt = float(dbt @ ce @ bh)
            dh = float(bt @ ce @ dbh)
            de = float(bt @ cde @ bh)
            out[k] = (val, dt, dh, de)
        for k in ["S2", "p"]:
            c = self.C_cells2[k][it, ih]
            val = float(bt @ c @ bh)
            dt = float(dbt @ c @ bh)
            dh = float(bt @ c @ dbh)
            out[k] = (val, dt, dh, 0.0)
        return out

    def check_structural_properties(self):
        """Verify symmetry, p >= 0, p == 0 near origin, and C^1 extension at faces."""
        report = {}
        # Even in theta: q, W, S1, G2, p; Odd in theta: Z, S2, G1
        max_sym_err = 0.0
        for k in ["q", "W", "S1", "G2"]:
            c = self.C[k]
            err = np.max(np.abs(c - c[:, ::-1, :]))
            max_sym_err = max(max_sym_err, float(err))
        for k in ["p"]:
            c = self.C[k]
            err = np.max(np.abs(c - c[:, ::-1]))
            max_sym_err = max(max_sym_err, float(err))
        for k in ["Z", "G1"]:
            c = self.C[k]
            err = np.max(np.abs(c + c[:, ::-1, :]))
            max_sym_err = max(max_sym_err, float(err))
        for k in ["S2"]:
            c = self.C[k]
            err = np.max(np.abs(c + c[:, ::-1]))
            max_sym_err = max(max_sym_err, float(err))
        report["max_symmetry_err"] = max_sym_err
        report["p_min_coeff"] = float(np.min(self.C["p"]))

        # Check face normal derivatives (for C^1 clamping: c[0]==c[1] and c[-1]==c[-2])
        face_errs = {}
        for k in ["q", "W", "Z", "S1", "G1", "G2"]:
            c = self.C[k]
            e_t0 = float(np.max(np.abs(c[0] - c[1])))
            e_t1 = float(np.max(np.abs(c[-1] - c[-2])))
            e_h0 = float(np.max(np.abs(c[:, 0] - c[:, 1])))
            e_h1 = float(np.max(np.abs(c[:, -1] - c[:, -2])))
            face_errs[k] = max(e_t0, e_t1, e_h0, e_h1)
        for k in ["S2", "p"]:
            c = self.C[k]
            e_t0 = float(np.max(np.abs(c[0] - c[1])))
            e_t1 = float(np.max(np.abs(c[-1] - c[-2])))
            e_h0 = float(np.max(np.abs(c[:, 0] - c[:, 1])))
            e_h1 = float(np.max(np.abs(c[:, -1] - c[:, -2])))
            face_errs[k] = max(e_t0, e_t1, e_h0, e_h1)
        report["max_face_normal_deriv_jump"] = max(face_errs.values())
        report["face_errs"] = face_errs
        report["gamma"] = self.gamma
        report["W_slope_e3"] = self.W_slope_e3
        return report

    def eval_fields(self, tau, theta, e):
        """
        Vectorized evaluation of normalized functions and their derivatives at
        1D arrays (tau, theta, e) of the same length N.
        Handles points outside the box according to FORMAT.md.
        """
        tau = np.asarray(tau, dtype=np.float64)
        theta = np.asarray(theta, dtype=np.float64)
        e = np.asarray(e, dtype=np.float64)

        t_min, t_max = self.kt[0], self.kt[-1]
        h_min, h_max = self.kh[0], self.kh[-1]
        e_min, e_max = self.ke[0], self.ke[-1]

        tau_c = np.clip(tau, t_min, t_max)
        theta_c = np.clip(theta, h_min, h_max)
        e_c = np.clip(e, e_min, e_max)

        in_t = (tau >= t_min) & (tau <= t_max)
        in_h = (theta >= h_min) & (theta <= h_max)
        in_e = e <= e_max

        st, Bt, dBt = eval_bspline_local(self.knots_t, self.kt, tau_c)
        sh, Bh, dBh = eval_bspline_local(self.knots_h, self.kh, theta_c)
        se, Be, dBe = eval_bspline_local(self.knots_e, self.ke, e_c)

        # Zero out derivatives outside the box (where functions are constant)
        dBt = np.where(in_t[:, None], dBt, 0.0)
        dBh = np.where(in_h[:, None], dBh, 0.0)
        dBe = np.where(in_e[:, None], dBe, 0.0)

        out = {}
        # Fast contraction on (N, 4, 4, 4) blocks using batched matmul
        for k in ["q", "W", "Z", "S1", "G1", "G2"]:
            blk = self.C_cells3[k][st, sh, se]  # (N, 4, 4, 4)
            # Contract e (last axis): (N, 4, 4)
            ce = np.einsum("nijk,nk->nij", blk, Be)
            cde = np.einsum("nijk,nk->nij", blk, dBe)
            # Contract h (axis 2): (N, 4)
            ce_h = np.einsum("nij,nj->ni", ce, Bh)
            ce_dh = np.einsum("nij,nj->ni", ce, dBh)
            cde_h = np.einsum("nij,nj->ni", cde, Bh)
            # Contract t (axis 1): (N,)
            val = np.sum(ce_h * Bt, axis=1)
            dt = np.sum(ce_h * dBt, axis=1)
            dh = np.sum(ce_dh * Bt, axis=1)
            de = np.sum(cde_h * Bt, axis=1)
            out[k] = [val, dt, dh, de]

        for k in ["S2", "p"]:
            blk = self.C_cells2[k][st, sh]  # (N, 4, 4)
            ch = np.einsum("nij,nj->ni", blk, Bh)
            cdh = np.einsum("nij,nj->ni", blk, dBh)
            val = np.sum(ch * Bt, axis=1)
            dt = np.sum(ch * dBt, axis=1)
            dh = np.sum(cdh * Bt, axis=1)
            out[k] = [val, dt, dh]

        # Apply normalization at origin
        out["q"][0] = out["q"][0] - self.q0
        out["S1"][0] = out["S1"][0] - self.S1_0
        out["G2"][0] = out["G2"][0] + self.G2_shift

        # W normalization & linear continuation for e > 3:
        # For e <= 3: W = W~(tau_c, theta_c, e) - W0 - e * We0; dW/de = dW~/de - We0
        # For e > 3:  W = W(tau_c, theta_c, 3) + (e - 3) * W_slope_e3; dW/de = W_slope_e3
        W_val_clamped = out["W"][0] - self.W0 - e_c * self.We0
        W_de_clamped = out["W"][3] - self.We0
        out["W"][0] = np.where(in_e, W_val_clamped, W_val_clamped + (e - e_max) * self.W_slope_e3)
        out["W"][3] = np.where(in_e, W_de_clamped, self.W_slope_e3)

        return out

    def build_matrix(self, tau, theta, e, cos_theta_override=None, inv_t_scaling=False):
        """
        Build the 7x7 symmetric matrix M of Q for arrays (tau, theta, e) of length N.
        Returns M of shape (N, 7, 7).
        If inv_t_scaling=True, divides row 0 and col 0 by t = exp(tau) (useful for large tau).
        """
        tau = np.asarray(tau, dtype=np.float64)
        theta = np.asarray(theta, dtype=np.float64)
        e = np.asarray(e, dtype=np.float64)
        N = len(tau)

        f = self.eval_fields(tau, theta, e)
        q, _, _, _ = f["q"]
        W, Wt, Wh, We = f["W"]
        Z, Zt, Zh, Ze = f["Z"]
        S1, S1t, S1h, S1e = f["S1"]
        S2, S2t, S2h = f["S2"]
        G1, G1t, G1h, G1e = f["G1"]
        G2, G2t, G2h, G2e = f["G2"]
        p, _, _ = f["p"]

        ct = np.cos(theta) if cos_theta_override is None else np.asarray(cos_theta_override, dtype=np.float64)

        M = np.zeros((N, 7, 7), dtype=np.float64)

        if not inv_t_scaling:
            t = np.exp(tau)
            t2 = t * t
            p00 = -p * (ct * ct) if self.no_overhang else -3.0 * p
            M[:, 0, 0] = (q - self.K) * (t2 - 1.0) + self.gamma * (t * ct - 1.0) + (W - e * We) + p00
            s0 = 1.0
        else:
            inv_t = np.exp(-tau)
            inv_t2 = inv_t * inv_t
            p00 = -p * (ct * ct) if self.no_overhang else -3.0 * p
            M[:, 0, 0] = (
                (q - self.K) * (1.0 - inv_t2)
                + self.gamma * (ct * inv_t - inv_t2)
                + ((W - e * We) + p00) * inv_t2
            )
            s0 = inv_t

        # Row 0 off-diagonals (divided by 2, and scaled by s0)
        p02 = 0.0 if self.no_overhang else -2.0 * p
        M[:, 0, 1] = 0.5 * s0 * (Wh + Zt - 2.0 * G1 + e * G1e)
        M[:, 0, 2] = 0.5 * s0 * (-Wt + Zh - 2.0 * G2 + e * G2e + p02)
        M[:, 0, 3] = 0.5 * s0 * (-q * self.lam - S1 + e * S1e)
        M[:, 0, 4] = 0.0
        M[:, 0, 5] = 0.5 * s0 * (Ze - S2)
        M[:, 0, 6] = 0.5 * s0 * (-q / self.lam + We)

        # (v, v) block
        vv = p + G2t - G1h
        M[:, 1, 1] = vv
        M[:, 2, 2] = vv

        # (v, m) block
        M[:, 1, 3] = -0.5 * S1h
        M[:, 1, 4] = 0.5 * S1t
        M[:, 1, 5] = 0.5 * (-S2h + G2e)
        M[:, 1, 6] = 0.5 * (S2t - G1e)

        M[:, 2, 3] = 0.5 * S1t
        M[:, 2, 4] = 0.5 * S1h
        M[:, 2, 5] = 0.5 * (S2t - G1e)
        M[:, 2, 6] = 0.5 * (S2h - G2e)

        # (m, m) block
        M[:, 3, 3] = 1.0
        M[:, 4, 4] = 1.0
        M[:, 5, 5] = 1.0
        M[:, 6, 6] = 1.0
        M[:, 3, 6] = -0.5 * (q + S1e)
        M[:, 4, 5] = 0.5 * (q + S1e)

        # Symmetrize
        M = np.triu(M) + np.triu(M, 1).transpose(0, 2, 1)
        return M

    def min_eig(self, tau, theta, e, cos_theta_override=None, inv_t_scaling=False):
        M = self.build_matrix(tau, theta, e, cos_theta_override=cos_theta_override, inv_t_scaling=inv_t_scaling)
        eigs = np.linalg.eigvalsh(M)
        return eigs[:, 0]


def nelder_mead(func, x0, bounds, step=0.05, max_iter=300, tol=1e-11):
    """Simple bounded Nelder-Mead minimizer in pure NumPy."""
    n = len(x0)
    lo = np.array([b[0] for b in bounds], dtype=np.float64)
    hi = np.array([b[1] for b in bounds], dtype=np.float64)

    def clip(x):
        return np.clip(x, lo, hi)

    simplex = np.zeros((n + 1, n), dtype=np.float64)
    simplex[0] = clip(np.asarray(x0, dtype=np.float64))
    for i in range(n):
        v = simplex[0].copy()
        s = step if (hi[i] - lo[i]) > 2 * step else 0.1 * (hi[i] - lo[i])
        if v[i] + s <= hi[i]:
            v[i] += s
        else:
            v[i] -= s
        simplex[i + 1] = clip(v)

    fvals = np.array([func(p) for p in simplex], dtype=np.float64)

    for _ in range(max_iter):
        order = np.argsort(fvals)
        simplex = simplex[order]
        fvals = fvals[order]
        if fvals[-1] - fvals[0] < tol and np.max(np.abs(simplex[-1] - simplex[0])) < tol:
            break

        centroid = np.mean(simplex[:-1], axis=0)
        xr = clip(centroid + 1.0 * (centroid - simplex[-1]))
        fr = func(xr)

        if fvals[0] <= fr < fvals[-2]:
            simplex[-1], fvals[-1] = xr, fr
        elif fr < fvals[0]:
            xe = clip(centroid + 2.0 * (xr - centroid))
            fe = func(xe)
            if fe < fr:
                simplex[-1], fvals[-1] = xe, fe
            else:
                simplex[-1], fvals[-1] = xr, fr
        else:
            xc = clip(centroid + 0.5 * (simplex[-1] - centroid))
            fc = func(xc)
            if fc < fvals[-1]:
                simplex[-1], fvals[-1] = xc, fc
            else:
                for i in range(1, n + 1):
                    simplex[i] = clip(simplex[0] + 0.5 * (simplex[i] - simplex[0]))
                    fvals[i] = func(simplex[i])

    return simplex[0], float(fvals[0])


def run_verification(cert, name):
    print("=" * 72)
    print(f"PART 1 FLOATING-POINT VERIFICATION: {name} (lambda = {cert.lam_str})")
    print("=" * 72)
    t0 = time.time()

    # 1. Structural checks
    struct = cert.check_structural_properties()
    print(f"K = {cert.K:.10f}, gamma = {struct['gamma']:.10f}, W_slope(e>=3) = {struct['W_slope_e3']:.10f}")
    print(f"Max symmetry error: {struct['max_symmetry_err']:.3e}")
    print(f"Min p coeff: {struct['p_min_coeff']:.3e}")
    print(f"Max face normal-deriv jump: {struct['max_face_normal_deriv_jump']:.3e}")

    h_max_dom = 101.0 / 64.0 if cert.no_overhang else 4.0
    e_min_dom = -cert.lam

    # 2. Region (1): Dense grid in the box [-3, 51/32] x [0, h_max_dom] x [-lam, 3], excluding origin ball r < 0.02
    nt, nh, ne = 120, 80, 50
    ts = np.linspace(-3.0, 51.0 / 32.0, nt)
    hs = np.linspace(0.0, h_max_dom, nh)
    # Include points very close to -lam
    es = np.concatenate([
        np.array([e_min_dom, e_min_dom + 1e-10, e_min_dom + 1e-6, e_min_dom + 1e-3]),
        np.linspace(e_min_dom + 0.01, 3.0, ne - 4),
    ])
    T, H, E = np.meshgrid(ts, hs, es, indexing="ij")
    T, H, E = T.ravel(), H.ravel(), E.ravel()
    r = np.sqrt(T * T + H * H + E * E)
    mask = r >= 0.02
    T1, H1, E1 = T[mask], H[mask], E[mask]
    eigs1 = cert.min_eig(T1, H1, E1)
    idx1 = int(np.argmin(eigs1))
    print(f"\n[Region 1: Box, r >= 0.02] ({len(T1)} pts)")
    print(f"  min eig = {eigs1[idx1]:.8e} at (tau={T1[idx1]:.5f}, theta={H1[idx1]:.5f}, e={E1[idx1]:.5f})")

    # Also specifically near e = -lam
    T_el, H_el = np.meshgrid(np.linspace(-3.0, 51.0 / 32.0, 150), np.linspace(0.0, h_max_dom, 100), indexing="ij")
    T_el, H_el = T_el.ravel(), H_el.ravel()
    E_el = np.full_like(T_el, e_min_dom)
    eigs_el = cert.min_eig(T_el, H_el, E_el)
    idx_el = int(np.argmin(eigs_el))
    print(f"[Near e = -lambda] ({len(T_el)} pts)")
    print(f"  min eig = {eigs_el[idx_el]:.8e} at (tau={T_el[idx_el]:.5f}, theta={H_el[idx_el]:.5f}, e={e_min_dom:.5f})")

    # Large e invariance check
    E_big = np.full_like(T_el[:500], 100.0)
    M3 = cert.build_matrix(T_el[:500], H_el[:500], np.full(500, 3.0))
    M100 = cert.build_matrix(T_el[:500], H_el[:500], E_big)
    print(f"[Large e >= 3 invariance] max |M(e=100) - M(e=3)| = {np.max(np.abs(M100 - M3)):.3e}")

    # 3. Region (2): Near origin r <= 0.05, scaled by diag(1/r, 1,...,1)
    print("\n[Region 2: Scaled neighbourhood of origin (row/col 0 divided by r)]")
    rng = np.random.default_rng(42)
    worst_scaled = np.inf
    worst_scaled_pt = None
    for rad in [0.05, 0.01, 1e-3, 1e-4, 2**-14, 1e-6, 1e-8]:
        # Sample unit hemisphere (theta >= 0) densely
        u = rng.normal(size=(4000, 3))
        u[:, 1] = np.abs(u[:, 1])
        u /= np.linalg.norm(u, axis=1, keepdims=True)
        pts = rad * u
        M_orig = cert.build_matrix(pts[:, 0], pts[:, 1], pts[:, 2])
        # Scale row 0 and col 0 by 1/rad
        M_orig[:, 0, :] /= rad
        M_orig[:, :, 0] /= rad
        ev = np.linalg.eigvalsh(M_orig)[:, 0]
        m_ev = float(np.min(ev))
        j = int(np.argmin(ev))
        if m_ev < worst_scaled:
            worst_scaled = m_ev
            worst_scaled_pt = (rad, pts[j, 0], pts[j, 1], pts[j, 2])
        print(f"  r = {rad:<9.2e}: min scaled eig = {m_ev:.8e}")

    # 4. Region (3): tau <= -3, 0 <= theta <= h_max_dom, -lam <= e <= 3
    # Matrix is affine in (t^2, t cos(theta)) for fixed (theta, e), with t in [0, exp(-3)]
    t3_vals = np.array([-3.0, -4.0, -6.0, -10.0, -30.0])
    T3, H3, E3 = np.meshgrid(t3_vals, np.linspace(0.0, h_max_dom, 80), np.linspace(e_min_dom, 3.0, 40), indexing="ij")
    eigs3 = cert.min_eig(T3.ravel(), H3.ravel(), E3.ravel())
    idx3 = int(np.argmin(eigs3))
    print(f"\n[Region 3: tau <= -3] ({len(eigs3)} pts)")
    print(f"  min eig = {eigs3[idx3]:.8e} at (tau={T3.ravel()[idx3]:.2f}, theta={H3.ravel()[idx3]:.5f}, e={E3.ravel()[idx3]:.5f})")

    # 5. Region (4): tau >= 51/32, scaled by 1/t (including 1/t -> 0)
    t4_vals = np.array([51.0 / 32.0, 2.0, 3.0, 5.0, 10.0, 50.0, 500.0])
    T4, H4, E4 = np.meshgrid(t4_vals, np.linspace(0.0, h_max_dom, 80), np.linspace(e_min_dom, 3.0, 40), indexing="ij")
    eigs4 = cert.min_eig(T4.ravel(), H4.ravel(), E4.ravel(), inv_t_scaling=True)
    idx4 = int(np.argmin(eigs4))
    print(f"[Region 4: tau >= 51/32 (1/t-scaled)] ({len(eigs4)} pts)")
    print(f"  min scaled eig = {eigs4[idx4]:.8e} at (tau={T4.ravel()[idx4]:.4f}, theta={H4.ravel()[idx4]:.5f}, e={E4.ravel()[idx4]:.5f})")

    if not cert.no_overhang:
        # 6. Region (5): |theta| >= 4, -3 <= tau <= 51/32, all cos(theta) in [-1, 1]
        T5, C5, E5 = np.meshgrid(
            np.linspace(-3.0, 51.0 / 32.0, 100),
            np.linspace(-1.0, 1.0, 41),
            np.linspace(e_min_dom, 3.0, 40),
            indexing="ij",
        )
        eigs5 = cert.min_eig(T5.ravel(), np.full(T5.size, 4.0), E5.ravel(), cos_theta_override=C5.ravel())
        idx5 = int(np.argmin(eigs5))
        print(f"[Region 5: |theta| >= 4, box tau] ({len(eigs5)} pts)")
        print(f"  min eig = {eigs5[idx5]:.8e} at (tau={T5.ravel()[idx5]:.5f}, cos_h={C5.ravel()[idx5]:.3f}, e={E5.ravel()[idx5]:.5f})")

        # 7. Region (6): Corners (tau <= -3 or tau >= 51/32) and |theta| >= 4
        T6a, C6a, E6a = np.meshgrid(
            np.array([-3.0, -5.0, -30.0]),
            np.array([-1.0, 0.0, 1.0]),
            np.linspace(e_min_dom, 3.0, 60),
            indexing="ij",
        )
        eigs6a = cert.min_eig(T6a.ravel(), np.full(T6a.size, 4.0), E6a.ravel(), cos_theta_override=C6a.ravel())
        T6b, C6b, E6b = np.meshgrid(
            np.array([51.0 / 32.0, 3.0, 10.0, 500.0]),
            np.array([-1.0, 0.0, 1.0]),
            np.linspace(e_min_dom, 3.0, 60),
            indexing="ij",
        )
        eigs6b = cert.min_eig(T6b.ravel(), np.full(T6b.size, 4.0), E6b.ravel(), cos_theta_override=C6b.ravel(), inv_t_scaling=True)
        print(f"[Region 6: Corners |theta| >= 4]")
        print(f"  tau <= -3:    min eig = {np.min(eigs6a):.8e}")
        print(f"  tau >= 51/32: min scaled eig = {np.min(eigs6b):.8e}")

    # 8. Active local minimization from many starting points (searching for negative eigenvalues)
    print("\n[Active local minimization search for negative eigenvalues]")
    bounds_box = [(-3.0, 51.0 / 32.0), (0.0, h_max_dom), (e_min_dom, 3.0)]

    # Pick top 15 worst grid points + 25 random points in the box (excluding r < 0.02)
    worst_idx = np.argsort(eigs1)[:15]
    starts = [np.array([T1[i], H1[i], E1[i]]) for i in worst_idx]
    for _ in range(25):
        pt = np.array([
            rng.uniform(-3.0, 51.0 / 32.0),
            rng.uniform(0.0, h_max_dom),
            rng.uniform(e_min_dom, 3.0),
        ])
        if np.linalg.norm(pt) >= 0.02:
            starts.append(pt)

    def obj_box(x):
        r2 = x[0] ** 2 + x[1] ** 2 + x[2] ** 2
        ev = float(cert.min_eig([x[0]], [x[1]], [x[2]])[0])
        # Penalize collapsing into the origin where the unscaled eig -> 0
        if r2 < 0.01 ** 2:
            return ev + 10.0 * (0.01 - math.sqrt(r2))
        return ev

    best_val = np.inf
    best_x = None
    for s in starts:
        x_opt, f_opt = nelder_mead(obj_box, s, bounds_box, step=0.04, max_iter=250)
        if np.linalg.norm(x_opt) >= 0.01 and f_opt < best_val:
            best_val = f_opt
            best_x = x_opt

    # Also optimize scaled eigenvalue on the whole box including arbitrarily close to origin!
    def obj_scaled(x):
        r = math.sqrt(x[0] ** 2 + x[1] ** 2 + x[2] ** 2)
        if r < 1e-7:
            return 1e6
        M = cert.build_matrix([x[0]], [x[1]], [x[2]])[0]
        scale = min(1.0, r)
        M[0, :] /= scale
        M[:, 0] /= scale
        return float(np.linalg.eigvalsh(M)[0])

    best_sc_val = np.inf
    best_sc_x = None
    sc_starts = starts[:10] + [
        np.array([rng.uniform(-0.05, 0.05), rng.uniform(0.0, 0.05), rng.uniform(-0.05, 0.05)])
        for _ in range(15)
    ]
    for s in sc_starts:
        x_opt, f_opt = nelder_mead(obj_scaled, s, bounds_box, step=0.01, max_iter=250)
        if f_opt < best_sc_val:
            best_sc_val = f_opt
            best_sc_x = x_opt

    print(f"  Min unscaled eig (r >= 0.01): {best_val:.8e} at {best_x}")
    print(f"  Min scaled eig   (all r>1e-7): {best_sc_val:.8e} at {best_sc_x}")
    print(f"  Done in {time.time() - t0:.2f}s\n")


if __name__ == "__main__":
    cert76 = Certificate(DATA_DIR / "certificate_076.json", no_overhang=False)
    run_verification(cert76, "Theorem 9 (general)")

    cert69 = Certificate(DATA_DIR / "certificate_069_no_overhang.json", no_overhang=True)
    run_verification(cert69, "Proposition 11 (no overhang)")
