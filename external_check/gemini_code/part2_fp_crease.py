"""
Part 2: Independent floating-point verification of Proposition 12
and properties (a)-(f) of the crease map in crease_map.npz / crease_map.json.

Computes the area coefficient k, A, B, and lambda^4 A + B at lambda = 0.6474
at multiple Gauss-Legendre quadrature resolutions to demonstrate convergence,
checks properties (a)-(f), and computes the sign-change stretch (-B/A)^(1/4).
"""

import json
import math
import time
from pathlib import Path
import numpy as np


DATA_DIR = Path(__file__).resolve().parent.parent / "crease_numerics"


def double_knot_cubic_vector(nodes):
    """Clamped cubic B-spline knot vector with DOUBLE interior knots (C^1)."""
    nodes = np.asarray(nodes, dtype=np.float64)
    inner = np.repeat(nodes[1:-1], 2)
    return np.concatenate([[nodes[0]] * 4, inner, [nodes[-1]] * 4])


def eval_c1_bspline_cell(knots, cell_idx, x):
    """
    Evaluate the 4 nonzero cubic B-spline basis functions and their 1st and 2nd
    derivatives on cell `cell_idx` at 1D array `x` inside [nodes[cell_idx], nodes[cell_idx+1]].
    In a double-interior-knot vector, cell `m` is span [knots[2*m+3], knots[2*m+4]],
    and the 4 nonzero basis functions are 2*m, 2*m+1, 2*m+2, 2*m+3.
    Returns B, dB, d2B each of shape (len(x), 4).
    """
    x = np.asarray(x, dtype=np.float64)
    idx = 2 * cell_idx + 3
    t = knots

    # Degree 1 (2 basis functions: idx-1, idx)
    denom1 = t[idx + 1] - t[idx]
    b1_0 = (t[idx + 1] - x) / denom1
    b1_1 = (x - t[idx]) / denom1

    # Degree 2 (3 basis functions: idx-2, idx-1, idx)
    d2_0 = t[idx + 1] - t[idx - 1]
    d2_1 = t[idx + 2] - t[idx]
    w2_0 = b1_0 / d2_0
    w2_1 = b1_1 / d2_1
    b2_0 = (t[idx + 1] - x) * w2_0
    b2_1 = (x - t[idx - 1]) * w2_0 + (t[idx + 2] - x) * w2_1
    b2_2 = (x - t[idx]) * w2_1

    # Degree 3 (4 basis functions: idx-3, idx-2, idx-1, idx)
    d3_0 = t[idx + 1] - t[idx - 2]
    d3_1 = t[idx + 2] - t[idx - 1]
    d3_2 = t[idx + 3] - t[idx]
    w3_0 = b2_0 / d3_0
    w3_1 = b2_1 / d3_1
    w3_2 = b2_2 / d3_2

    b3_0 = (t[idx + 1] - x) * w3_0
    b3_1 = (x - t[idx - 2]) * w3_0 + (t[idx + 2] - x) * w3_1
    b3_2 = (x - t[idx - 1]) * w3_1 + (t[idx + 3] - x) * w3_2
    b3_3 = (x - t[idx]) * w3_2

    # First derivatives of degree 3:
    db3_0 = -3.0 * w3_0
    db3_1 = 3.0 * (w3_0 - w3_1)
    db3_2 = 3.0 * (w3_1 - w3_2)
    db3_3 = 3.0 * w3_2

    # First derivatives of degree 2 (needed for second derivatives of degree 3):
    db2_0 = -2.0 * b1_0 / d2_0
    db2_1 = 2.0 * (b1_0 / d2_0 - b1_1 / d2_1)
    db2_2 = 2.0 * b1_1 / d2_1

    dw3_0 = db2_0 / d3_0
    dw3_1 = db2_1 / d3_1
    dw3_2 = db2_2 / d3_2

    d2b3_0 = -3.0 * dw3_0
    d2b3_1 = 3.0 * (dw3_0 - dw3_1)
    d2b3_2 = 3.0 * (dw3_1 - dw3_2)
    d2b3_3 = 3.0 * dw3_2

    B = np.stack([b3_0, b3_1, b3_2, b3_3], axis=1)
    dB = np.stack([db3_0, db3_1, db3_2, db3_3], axis=1)
    d2B = np.stack([d2b3_0, d2b3_1, d2b3_2, d2b3_3], axis=1)
    return B, dB, d2B


class CreaseMap:
    def __init__(self, npz_path=None):
        if npz_path is None:
            npz_path = DATA_DIR / "crease_map.npz"
        d = np.load(npz_path)
        self.sk = d["sk"].astype(np.float64)
        self.tk = d["tk"].astype(np.float64)
        self.c1 = d["c1"].astype(np.float64).copy()
        self.c2_orig = d["c2"].astype(np.float64).copy()
        self.h = float(d["h"])

        self.knots_s = double_knot_cubic_vector(self.sk)
        self.knots_t = double_knot_cubic_vector(self.tk)
        self.ns_cells = len(self.sk) - 1  # 36
        self.nt_cells = len(self.tk) - 1  # 10

        self.c2 = self.c2_orig.copy()
        self.apply_c1_matching()

    def apply_c1_matching(self):
        """Adjustment 2: c2[1, j] = c2[0, j] + (c2[0, j] + h) * (sk[1] - sk[0]) / 3."""
        ds0 = self.sk[1] - self.sk[0]
        self.c2[1, :] = self.c2[0, :] + (self.c2[0, :] + self.h) * ds0 / 3.0

    def set_k(self, k_val):
        """Set area coefficient k = c2[36, 21] and reapply C^1 matching."""
        self.c2[36, 21] = k_val
        self.apply_c1_matching()

    def eval_cell_grid(self, is_cell, it_cell, s_pts, y_pts):
        """
        Evaluate U, Us, Ut, Uss, Ust and W, Ws, Wt, Wss, Wst on tensor grid s_pts x y_pts
        within cell (is_cell, it_cell). Here t = Theta = (pi/2)*y, so d/dTheta = (2/pi) d/dy.
        Returns dict of arrays of shape (len(s_pts), len(y_pts)).
        """
        Bs, dBs, d2Bs = eval_c1_bspline_cell(self.knots_s, is_cell, s_pts)
        By, dBy, _ = eval_c1_bspline_cell(self.knots_t, it_cell, y_pts)

        s0 = 2 * is_cell
        t0 = 2 * it_cell
        C1 = self.c1[s0:s0 + 4, t0:t0 + 4]
        C2 = self.c2[s0:s0 + 4, t0:t0 + 4]

        inv_P = 2.0 / math.pi  # d/dTheta = (2/pi) d/dy

        # U derivatives
        C1_By = C1 @ By.T        # (4, ny)
        C1_dBy = C1 @ dBy.T      # (4, ny)
        U = Bs @ C1_By
        Us = dBs @ C1_By
        Uss = d2Bs @ C1_By
        Ut = inv_P * (Bs @ C1_dBy)
        Ust = inv_P * (dBs @ C1_dBy)

        # W derivatives
        C2_By = C2 @ By.T
        C2_dBy = C2 @ dBy.T
        W = Bs @ C2_By
        Ws = dBs @ C2_By
        Wss = d2Bs @ C2_By
        Wt = inv_P * (Bs @ C2_dBy)
        Wst = inv_P * (dBs @ C2_dBy)

        return {
            "U": U, "Us": Us, "Ut": Ut, "Uss": Uss, "Ust": Ust,
            "W": W, "Ws": Ws, "Wt": Wt, "Wss": Wss, "Wst": Wst,
        }

    def eval_F_and_J(self, is_cell, it_cell, s_pts, y_pts):
        """Evaluate F0, F1, F2, F3, J and J_s on tensor grid s_pts x y_pts in cell."""
        d = self.eval_cell_grid(is_cell, it_cell, s_pts, y_pts)
        S = s_pts[:, None]
        Th = (0.5 * math.pi) * y_pts[None, :]
        sinT = np.sin(Th)
        cosT = np.cos(Th)
        emS = np.exp(-S)

        f1 = sinT + d["U"] + d["Us"]
        g1 = cosT + d["Ut"]
        f2 = emS * d["Ws"] - cosT
        g2 = sinT + emS * d["Wt"]
        J = f1 * g2 - g1 * f2

        f1s = d["Us"] + d["Uss"]
        g1s = d["Ust"]
        f2s = emS * (d["Wss"] - d["Ws"])
        g2s = emS * (d["Wst"] - d["Wt"])
        Js = f1s * g2 + f1 * g2s - g1s * f2 - g1 * f2s

        return f1, g1, f2, g2, J, Js

    def eval_tip_profile(self, it_cell, y_pts):
        """
        For s <= -4: U(s, Th) = U(-4, Th), W(s, Th) + h = e^(s+4)(W(-4, Th) + h).
        Returns f1, g1, f2, g2, J (1D arrays of shape (len(y_pts),)), independent of s.
        """
        By, dBy, _ = eval_c1_bspline_cell(self.knots_t, it_cell, y_pts)
        t0 = 2 * it_cell
        # At s = -4, only basis 0 of s is 1, others 0 -> row 0 of c1, c2
        c1_0 = self.c1[0, t0:t0 + 4]
        c2_0 = self.c2[0, t0:t0 + 4]

        inv_P = 2.0 / math.pi
        U = By @ c1_0
        Ut = inv_P * (dBy @ c1_0)
        W = By @ c2_0
        Wt = inv_P * (dBy @ c2_0)

        Th = (0.5 * math.pi) * y_pts
        sinT = np.sin(Th)
        cosT = np.cos(Th)
        e4 = math.exp(4.0)

        f1 = sinT + U
        g1 = cosT + Ut
        f2 = e4 * (W + self.h) - cosT
        g2 = sinT + e4 * Wt
        J = f1 * g2 - g1 * f2
        return f1, g1, f2, g2, J

    def area_excess(self, nq=16):
        """Compute int_Q (J - 1) dX using nq-point Gauss-Legendre per cell, including s <= -4."""
        xi, wi = np.polynomial.legendre.leggauss(nq)
        # Map [-1, 1] -> [0, 1]
        u = 0.5 * (xi + 1.0)
        wu = 0.5 * wi

        total = 0.0
        # Tip region s <= -4: int_{-inf}^{-4} e^{2s} ds = e^{-8}/2, dTheta = (pi/2) dy
        tip_int = 0.0
        for it in range(self.nt_cells):
            y0, y1 = self.tk[it], self.tk[it + 1]
            dy = y1 - y0
            y_pts = y0 + dy * u
            _, _, _, _, J = self.eval_tip_profile(it, y_pts)
            tip_int += dy * float(np.sum(wu * (J - 1.0)))
        total += 0.5 * math.exp(-8.0) * (0.5 * math.pi) * tip_int

        # Grid cells -4 <= s <= 7
        for is_c in range(self.ns_cells):
            s0, s1 = self.sk[is_c], self.sk[is_c + 1]
            ds = s1 - s0
            s_pts = s0 + ds * u
            w_s = ds * wu * np.exp(2.0 * s_pts)
            for it in range(self.nt_cells):
                y0, y1 = self.tk[it], self.tk[it + 1]
                dy = y1 - y0
                y_pts = y0 + dy * u
                w_y = dy * wu * (0.5 * math.pi)
                _, _, _, _, J, _ = self.eval_F_and_J(is_c, it, s_pts, y_pts)
                total += float(w_s @ (J - 1.0) @ w_y)
        return total

    def solve_area_k(self, nq=16):
        """Solve int_Q (J - 1) dX = 0 for k = c2[36, 21] (affine in k)."""
        k0 = self.c2_orig[36, 21]
        self.set_k(k0)
        I0 = self.area_excess(nq=nq)
        self.set_k(k0 + 1.0)
        I1 = self.area_excess(nq=nq)
        slope = I1 - I0
        k_star = k0 - I0 / slope
        self.set_k(k_star)
        res = self.area_excess(nq=nq)
        return k_star, slope, k_star - k0, res

    def compute_A_B(self, nq=16):
        """
        Compute A and B for psi* = psi o M^{-1} over Q using nq-point Gauss-Legendre
        quadrature per cell (with exact sub-cell Gauss integration for hat_R^2, hat_Theta, d_s hat_Theta).
        """
        xi, wi = np.polynomial.legendre.leggauss(nq)
        u = 0.5 * (xi + 1.0)
        wu = 0.5 * wi

        # 1. Tip region s <= -4
        # a_tip = (2/pi) int_0^{pi/2} J dTheta = int_0^1 J dy
        a_tip = 0.0
        for it in range(self.nt_cells):
            y0, y1 = self.tk[it], self.tk[it + 1]
            dy = y1 - y0
            y_pts = y0 + dy * u
            _, _, _, _, J = self.eval_tip_profile(it, y_pts)
            a_tip += dy * float(np.sum(wu * J))

        # Energy contribution of s <= -4 (kappa^2 = a_tip, d_s hat_Theta = 0)
        A_tip = 0.0
        B_tip = 0.0
        pref_tip = 0.5 * math.exp(-8.0) * (0.5 * math.pi)
        for it in range(self.nt_cells):
            y0, y1 = self.tk[it], self.tk[it + 1]
            dy = y1 - y0
            y_pts = y0 + dy * u
            f1, g1, f2, g2, J = self.eval_tip_profile(it, y_pts)
            e1 = J * (f1 * f1 / a_tip + g1 * g1 * a_tip / (J * J)) - J
            e2 = J * (f2 * f2 / a_tip + g2 * g2 * a_tip / (J * J)) - J
            A_tip += pref_tip * dy * float(np.sum(wu * e1))
            B_tip += pref_tip * dy * float(np.sum(wu * e2))

        # 2. Grid cells -4 <= s <= 7
        A_grid = 0.0
        B_grid = 0.0
        Rhat2_cell_start = a_tip * math.exp(-8.0)

        # Precompute sub-interval Gauss nodes on [0, u_p] for each p in 0..nq-1:
        # u_sub[p, q] = u[p] * u[q], weight = u[p] * wu[q]
        u_sub = u[:, None] * u[None, :]        # (nq, nq)
        wu_sub = u[:, None] * wu[None, :]      # (nq, nq)

        for is_c in range(self.ns_cells):
            s0, s1 = self.sk[is_c], self.sk[is_c + 1]
            ds = s1 - s0
            s_pts = s0 + ds * u
            w_s = ds * wu * np.exp(2.0 * s_pts)

            # Compute a(s) at s_pts AND at sub-interval points s_sub for hat_R^2(s_pts)
            # First compute a(s) at s_pts and a'(s) at s_pts, plus cell integrals of J and J_s in y
            a_s = np.zeros(nq, dtype=np.float64)
            ap_s = np.zeros(nq, dtype=np.float64)
            J_cell_int = np.zeros((self.nt_cells, nq), dtype=np.float64)
            Js_cell_int = np.zeros((self.nt_cells, nq), dtype=np.float64)

            # Evaluate a(s_sub) for hat_R^2(s_p) = Rhat2_start + 2 * int_{s0}^{s_p} a(s') e^{2s'} ds'
            s_sub_flat = (s0 + ds * u_sub).ravel()  # (nq*nq,)
            a_sub_flat = np.zeros(nq * nq, dtype=np.float64)
            for it in range(self.nt_cells):
                y0, y1 = self.tk[it], self.tk[it + 1]
                dy = y1 - y0
                y_pts = y0 + dy * u
                _, _, _, _, J_sub, _ = self.eval_F_and_J(is_c, it, s_sub_flat, y_pts)
                a_sub_flat += dy * (J_sub @ wu)
            a_sub = a_sub_flat.reshape(nq, nq)
            s_sub = s0 + ds * u_sub
            Rhat2_s = Rhat2_cell_start + 2.0 * ds * np.sum(wu_sub * a_sub * np.exp(2.0 * s_sub), axis=1)

            # Also advance Rhat2_cell_start to s1 using full cell integral at s_pts
            for it in range(self.nt_cells):
                y0, y1 = self.tk[it], self.tk[it + 1]
                dy = y1 - y0
                y_pts = y0 + dy * u
                _, _, _, _, J, Js = self.eval_F_and_J(is_c, it, s_pts, y_pts)
                c_J = dy * (J @ wu)
                c_Js = dy * (Js @ wu)
                J_cell_int[it] = c_J
                Js_cell_int[it] = c_Js
                a_s += c_J
                ap_s += c_Js

            Rhat2_cell_start += 2.0 * ds * float(np.sum(wu * a_s * np.exp(2.0 * s_pts)))
            kappa2_s = Rhat2_s * np.exp(-2.0 * s_pts)

            # Now integrate over y-cells with exact cumulative int_0^Theta J dTheta' and int_0^Theta Js dTheta'
            cum_J = np.zeros(nq, dtype=np.float64)
            cum_Js = np.zeros(nq, dtype=np.float64)
            for it in range(self.nt_cells):
                y0, y1 = self.tk[it], self.tk[it + 1]
                dy = y1 - y0
                y_pts = y0 + dy * u
                w_y = dy * wu * (0.5 * math.pi)

                f1, g1, f2, g2, J, Js = self.eval_F_and_J(is_c, it, s_pts, y_pts)

                # Sub-interval integrals from y0 to y_pts[q]
                y_sub_flat = (y0 + dy * u_sub).ravel()  # (nq*nq,)
                _, _, _, _, J_ysub, Js_ysub = self.eval_F_and_J(is_c, it, s_pts, y_sub_flat)
                J_ysub = J_ysub.reshape(nq, nq, nq)    # (s_idx, y_p, y_sub_q)
                Js_ysub = Js_ysub.reshape(nq, nq, nq)

                part_J = dy * np.einsum("spq,pq->sp", J_ysub, wu_sub)
                part_Js = dy * np.einsum("spq,pq->sp", Js_ysub, wu_sub)

                # Note: int_0^Theta J dTheta' = (pi/2) * (cum_J + part_J)
                int_J = (0.5 * math.pi) * (cum_J[:, None] + part_J)
                int_Js = (0.5 * math.pi) * (cum_Js[:, None] + part_Js)

                a_col = a_s[:, None]
                ap_col = ap_s[:, None]
                k2_col = kappa2_s[:, None]

                hat_Th = int_J / a_col
                ds_hat_Th = int_Js / a_col - (ap_col / a_col) * hat_Th

                t1 = f1 / a_col - g1 * ds_hat_Th / J
                e1 = J * (k2_col * t1 * t1 + (g1 * g1) * (a_col * a_col) / (k2_col * J * J)) - J

                t2 = f2 / a_col - g2 * ds_hat_Th / J
                e2 = J * (k2_col * t2 * t2 + (g2 * g2) * (a_col * a_col) / (k2_col * J * J)) - J

                A_grid += float(w_s @ e1 @ w_y)
                B_grid += float(w_s @ e2 @ w_y)

                cum_J += J_cell_int[it]
                cum_Js += Js_cell_int[it]

        return A_tip + A_grid, B_tip + B_grid, Rhat2_cell_start - math.exp(14.0)

    def check_properties(self):
        """Check properties (a)-(f) in Section 4.1."""
        print("\n[Properties (a)-(f) checks]")
        # Axis check: U(s, 0) == 0
        max_axis_U = float(np.max(np.abs(self.c1[:, 0])))
        print(f"  Axis U(s, 0) = 0: max |c1[:, 0]| = {max_axis_U:.3e}")

        # (a) U = -1 for Theta = pi/2 (y = 1), s <= 0
        idx_s0 = int(np.where(self.sk == 0.0)[0][0])
        # Basis functions active for s <= 0 are 0 .. 2*idx_s0 (inclusive? Check at s=0: basis 2*idx_s0 has value 1)
        # Let's check densely on all cells with s <= 0 at y = 1
        max_err_a = 0.0
        for is_c in range(idx_s0):
            s_pts = np.linspace(self.sk[is_c], self.sk[is_c + 1], 50)
            d = self.eval_cell_grid(is_c, self.nt_cells - 1, s_pts, np.array([1.0]))
            max_err_a = max(max_err_a, float(np.max(np.abs(d["U"] + 1.0))))
        print(f"  (a) U(s, pi/2) = -1 for s <= 0: max |U + 1| = {max_err_a:.3e}")

        # (b) Tip self-similarity and C^1 matching at s = -4
        # Check U_s(-4, y) = 0 and W_s(-4, y) = W(-4, y) + h
        y_dense = np.linspace(0.0, 1.0, 50)
        max_Us_m4 = 0.0
        max_Ws_err = 0.0
        for it in range(self.nt_cells):
            y_pts = np.linspace(self.tk[it], self.tk[it + 1], 20)
            d = self.eval_cell_grid(0, it, np.array([-4.0]), y_pts)
            max_Us_m4 = max(max_Us_m4, float(np.max(np.abs(d["Us"]))))
            max_Ws_err = max(max_Ws_err, float(np.max(np.abs(d["Ws"] - (d["W"] + self.h)))))
        print(f"  (b) s=-4 C^1 matching: max |Us(-4)| = {max_Us_m4:.3e}, max |Ws(-4)-(W(-4)+h)| = {max_Ws_err:.3e}, h = {self.h:.12f}")

        # (c) U = W = 0 for s >= 7 with C^1 matching (last two rows of c1 and c2 are 0)
        max_c1_end = float(np.max(np.abs(self.c1[-2:, :])))
        max_c2_end = float(np.max(np.abs(self.c2[-2:, :])))
        print(f"  (c) s=7 C^1 matching to 0: max |c1[-2:]| = {max_c1_end:.3e}, max |c2[-2:]| = {max_c2_end:.3e}")

        # (d) J >= 0.988 everywhere on Q (including s <= -4)
        min_J = np.inf
        min_J_loc = None
        for it in range(self.nt_cells):
            y_pts = np.linspace(self.tk[it], self.tk[it + 1], 60)
            _, _, _, _, J = self.eval_tip_profile(it, y_pts)
            jmin = float(np.min(J))
            if jmin < min_J:
                min_J = jmin
                min_J_loc = (-4.0, float(y_pts[int(np.argmin(J))]))
        for is_c in range(self.ns_cells):
            s_pts = np.linspace(self.sk[is_c], self.sk[is_c + 1], 40)
            for it in range(self.nt_cells):
                y_pts = np.linspace(self.tk[it], self.tk[it + 1], 40)
                _, _, _, _, J, _ = self.eval_F_and_J(is_c, it, s_pts, y_pts)
                jmin = float(np.min(J))
                if jmin < min_J:
                    min_J = jmin
                    idx_min = np.unravel_index(int(np.argmin(J)), J.shape)
                    min_J_loc = (float(s_pts[idx_min[0]]), float(y_pts[idx_min[1]]))
        print(f"  (d) min J = {min_J:.8f} at (s={min_J_loc[0]:.5f}, y={min_J_loc[1]:.5f}) (claim: >= 0.988)")

        # (e) d_R psi_1 > 0 on free surface Theta = pi/2, s > 0
        min_f1_free = np.inf
        min_f1_s = None
        min_f1_beyond = np.inf
        for is_c in range(idx_s0, self.ns_cells):
            s_pts = np.linspace(self.sk[is_c], self.sk[is_c + 1], 100)
            if is_c == idx_s0:
                s_pts = s_pts[1:]  # s > 0 strictly
            f1, _, _, _, _, _ = self.eval_F_and_J(is_c, self.nt_cells - 1, s_pts, np.array([1.0]))
            m = float(np.min(f1))
            if m < min_f1_free:
                min_f1_free = m
                min_f1_s = float(s_pts[int(np.argmin(f1))])
            if is_c > idx_s0:
                min_f1_beyond = min(min_f1_beyond, m)
        # Also check Bernstein coeffs of 1 + U(., pi/2) on first cell with s > 0
        c_first = 1.0 + self.c1[2 * idx_s0:2 * idx_s0 + 4, -1]
        print(f"  (e) d_R psi_1 on free surface s > 0: min = {min_f1_free:.6e} (at s={min_f1_s:.5f}), beyond 1st cell: min = {min_f1_beyond:.6f}")
        print(f"      1 + U(., pi/2) B-spline/Bernstein coeffs on 1st cell s>0: {np.round(c_first, 6)}")

        # (f) At R = 1 (s = 0), Theta = pi/2 (y = 1): psi_2 = -R cos(pi/2) + W(0, 1) = W(0, 1)
        d0 = self.eval_cell_grid(idx_s0, self.nt_cells - 1, np.array([0.0]), np.array([1.0]))
        psi2_end = float(d0["W"][0, 0])
        print(f"  (f) psi_2(R=1, Theta=pi/2) = {psi2_end:.10f} > -h = {-self.h:.10f} (margin = {psi2_end + self.h:.10f})")


def main():
    t0 = time.time()
    print("=" * 72)
    print("PART 2 FLOATING-POINT VERIFICATION: Proposition 12 (crease_map.npz)")
    print("=" * 72)

    # Verify crease_map.npz == crease_map.json
    with open(DATA_DIR / "crease_map.json") as f:
        jd = json.load(f)
    nd = np.load(DATA_DIR / "crease_map.npz")
    max_diff = max(
        float(np.max(np.abs(nd["sk"] - np.array(jd["sk"])))),
        float(np.max(np.abs(nd["tk"] - np.array(jd["tk"])))),
        float(np.max(np.abs(nd["c1"] - np.array(jd["c1"])))),
        float(np.max(np.abs(nd["c2"] - np.array(jd["c2"])))),
        abs(float(nd["h"]) - float(jd["h"])),
    )
    print(f"Max diff between crease_map.npz and crease_map.json: {max_diff:.3e}")

    cm = CreaseMap()
    lam = 0.6474
    lam4 = lam ** 4

    print("\n[Convergence across Gauss-Legendre resolutions]")
    for nq in [8, 12, 16]:
        ts = time.time()
        k_star, slope, dk, area_res = cm.solve_area_k(nq=nq)
        A, B, rhat_err = cm.compute_A_B(nq=nq)
        val = lam4 * A + B
        lam_crit = (-B / A) ** 0.25
        print(f"  nq = {nq:2d} ({time.time() - ts:.2f}s):")
        print(f"    k*       = {k_star:.15f}  (dk = {dk:+.6e}, slope = {slope:.8f}, area_res = {area_res:+.3e})")
        print(f"    A        = {A:.12f}")
        print(f"    B        = {B:.12f}")
        print(f"    lam^4A+B = {val:+.10e}  (at lam = {lam})")
        print(f"    lam_sign = {lam_crit:.12f}  (Rhat^2(7)-e^14 = {rhat_err:+.3e})")

    cm.check_properties()
    print(f"\nTotal time: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
