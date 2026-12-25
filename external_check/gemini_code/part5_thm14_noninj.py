"""
Part 5 (Optional): Independent numerical computation of S in Appendix B
(Theorem 14: stability without injectivity, lambda_c~ <= 0.9454) directly from Table 1.

Computes the harmonic kernel K_w(zeta) from the 7 disc families and 4 wedge-exterior
families with the exact weights in Table 1, uses harmonic Taylor expansion in w
(integrated analytically over |w| < tau_0), and integrates over zeta in {|zeta| > tau_1}
with convergence checks across multiple grid resolutions.
"""

import math
import time
import numpy as np


E_VAL = 0.29
TAU1 = 0.68
TC = 1.0 / (2.0 - E_VAL)
TAU0 = 2.0 * TC - TAU1  # ~ 0.4895906432748538

DISCS = [
    (0.05, (57, 53, 5)),
    (0.15, (22, 86, 55)),
    (0.30, (11, 67, 55)),
    (0.60, (10, 46, 63)),
    (1.20, (0, 30, 67)),
    (2.50, (0, 0, 58)),
    (5.00, (0, 0, 50)),
]

WEDGES = [
    (40.0, (0, 0, 36)),
    (55.0, (0, 0, 67)),
    (70.0, (0, 0, 91)),
    (85.0, (0, 0, 71)),
]


def density_p(xi, w0, w1, w2):
    """3 * [w0*(1-xi)^2 + 2*w1*xi*(1-xi) + w2*xi^2] / 1000."""
    om = 1.0 - xi
    return 0.003 * (w0 * om * om + 2.0 * w1 * xi * om + w2 * xi * xi)


def rho_fn(r_abs):
    """rho(zeta) = kappa(|zeta|) - e for |zeta| > tau1."""
    return np.where(r_abs < 1.4, (2.0 - E_VAL) - 1.0 / r_abs, 4.0 / 7.0 - E_VAL)


def eval_K_on_circle(zeta_x, zeta_y, w_pts):
    """
    Evaluate K_w(zeta) for arrays zeta_x, zeta_y of shape (M,) and complex array w_pts of shape (Nw,).
    Returns K of shape (M, Nw).
    """
    zx = zeta_x[:, None]
    zy = zeta_y[:, None]
    wx = w_pts.real[None, :]
    wy = w_pts.imag[None, :]
    K = np.zeros((len(zeta_x), len(w_pts)), dtype=np.float64)
    inv_span = 1.0 / (1.0 - TAU1)

    # 1. Discs B(-b, r), r = |zeta + b|
    for b, (w0, w1, w2) in DISCS:
        dx = zeta_x + b
        r = np.hypot(dx, zeta_y)
        xi = (r - b - TAU1) * inv_span
        mask = (xi > 0.0) & (xi < 1.0)
        if not np.any(mask):
            continue
        rm = r[mask, None]
        pm = density_p(xi[mask], w0, w1, w2)[:, None] * inv_span
        # P_disc(w, zeta) = (r^2 - |w + b|^2) / (2 * pi * r * |zeta - w|^2)
        num = rm * rm - ((wx + b) ** 2 + wy ** 2)
        den = (2.0 * math.pi * rm) * ((zx[mask] - wx) ** 2 + (zy[mask] - wy) ** 2)
        K[mask] += pm * (num / den)

    # 2. Wedges C \ {v + l e^{i gamma} : l >= 0, |gamma| <= beta}
    # By symmetry in y, use abs_y = |zeta_y|; upper ray (y > 0) has T = -l^alpha, lower ray (y < 0) has T = +l^alpha
    abs_y = np.abs(zeta_y)
    sgn_y = np.where(zeta_y >= 0.0, 1.0, -1.0)
    for deg, (w0, w1, w2) in WEDGES:
        beta = math.radians(deg)
        sinb = math.sin(beta)
        cotb = math.cos(beta) / sinb
        alpha = math.pi / (2.0 * (math.pi - beta))

        ell = abs_y / sinb
        v = zeta_x - abs_y * cotb
        xi = (v - TAU1) * inv_span
        mask = (xi > 0.0) & (xi < 1.0) & (ell > 0.0)
        if not np.any(mask):
            continue

        pm = density_p(xi[mask], w0, w1, w2)[:, None] * (inv_span / sinb)
        vm = v[mask, None]
        lm = ell[mask, None]
        sgm = sgn_y[mask, None]

        # Phi(w) = (-(w - v))^alpha = ((v - wx) - i*wy)^alpha
        # Note v > tau1 > tau0 >= |w|, so v - wx > 0 -> principal arg in (-pi/2, pi/2)!
        rx = vm - wx
        ry = -wy
        rad = np.hypot(rx, ry)
        ang = np.arctan2(ry, rx)
        rad_a = rad ** alpha
        X = rad_a * np.cos(alpha * ang)
        Y = rad_a * np.sin(alpha * ang)

        T = -sgm * (lm ** alpha)
        dT_dl = alpha * (lm ** (alpha - 1.0))
        P_w = (dT_dl / math.pi) * (X / (X * X + (Y - T) ** 2))
        K[mask] += pm * P_w

    return K


def compute_w_integral_of_K2(zeta_x, zeta_y, n_theta=64, r_sample=None):
    """
    For each zeta = (zeta_x[i], zeta_y[i]), compute
        I(zeta) = int_{|w| < tau0} (1/|w| + e - 2) K_w(zeta)^2 dA(w)
    by evaluating K_w(zeta) on the circle |w| = r_sample (default tau0),
    taking the real FFT to extract harmonic Fourier modes a_m, b_m, and
    summing analytically with weights W_m = int_0^{tau0} r^{2m} (1 - (2-e)*r) dr!
    """
    if r_sample is None:
        r_sample = TAU0
    phis = np.linspace(0.0, 2.0 * math.pi, n_theta, endpoint=False)
    w_pts = r_sample * np.exp(1j * phis)
    K = eval_K_on_circle(zeta_x, zeta_y, w_pts)  # (M, n_theta)

    # Real FFT: F[k] = sum_j K[j] e^{-i 2 pi k j / N}
    # For k = 0: a_0 = F[0] / N
    # For 1 <= k < N/2: (a_k^2 + b_k^2) * r_sample^{2k} = (2 * |F[k]| / N)^2 = 4 |F[k]|^2 / N^2
    F = np.fft.rfft(K, axis=1) / n_theta
    n_modes = F.shape[1]
    ms = np.arange(n_modes, dtype=np.float64)
    # W_m = tau0^{2m+1}/(2m+1) - (2-e)*tau0^{2m+2}/(2m+2)
    # Note: since we sampled at r_sample = tau0, |F[m]|^2 already contains tau0^{2m}!
    # So int_0^{tau0} (r/tau0)^{2m} (1 - (2-e)*r) dr = tau0/(2m+1) - (2-e)*tau0^2/(2m+2)
    Wm_scaled = TAU0 / (2.0 * ms + 1.0) - (2.0 - E_VAL) * (TAU0 ** 2) / (2.0 * ms + 2.0)

    # int_0^{2pi} K^2 dphi = 2*pi * |F[0]|^2 + pi * sum_{m>=1} 4 |F[m]|^2 (for r = tau0)
    # Wait: for m = N/2 (Nyquist), factor is 2*pi, negligible at N=64 since tau0^64 ~ 1e-20.
    mag2 = (F.real ** 2 + F.imag ** 2)
    weights = np.full(n_modes, 4.0 * math.pi)
    weights[0] = 2.0 * math.pi
    if n_theta % 2 == 0:
        weights[-1] = 2.0 * math.pi

    I_zeta = mag2 @ (weights * Wm_scaled)
    return I_zeta


def compute_S(n_r_inner=120, n_r_outer=100, n_phi=180, n_theta_w=48):
    """
    Integrate I(zeta) / rho(zeta) over |zeta| > tau1 in polar coordinates around z = 1
    (to cleanly resolve the singularity near zeta = 1 where v -> 1 and r -> b + 1!)
    using symmetry y -> -y (integrate upper half-plane y > 0 and multiply by 2).
    """
    # Use polar coordinates centered at zeta = 1: zeta = 1 + u * e^{i psi}, psi in (0, pi)
    # Split u into log-spaced intervals from u_min = 1e-6 to u_max = 30.0 (plus analytical tail u > 30)
    u_edges = np.concatenate([
        np.geomspace(1e-6, 0.5, n_r_inner),
        np.geomspace(0.5, 30.0, n_r_outer)[1:],
    ])
    # 2-point Gauss-Legendre on each (u, psi) cell
    g_x = np.array([-1.0 / math.sqrt(3.0), 1.0 / math.sqrt(3.0)])
    psi_edges = np.linspace(0.0, math.pi, n_phi + 1)

    u_pts = []
    u_wts = []
    for i in range(len(u_edges) - 1):
        a, b = u_edges[i], u_edges[i + 1]
        c, h = 0.5 * (a + b), 0.5 * (b - a)
        u_pts.extend(c + h * g_x)
        u_wts.extend([h, h])
    u_pts = np.array(u_pts)
    u_wts = np.array(u_wts)

    p_pts = []
    p_wts = []
    for j in range(len(psi_edges) - 1):
        a, b = psi_edges[j], psi_edges[j + 1]
        c, h = 0.5 * (a + b), 0.5 * (b - a)
        p_pts.extend(c + h * g_x)
        p_wts.extend([h, h])
    p_pts = np.array(p_pts)
    p_wts = np.array(p_wts)

    # Integrate in chunks of u to keep memory low
    S_total = 0.0
    norm_check = 0.0
    for i0 in range(0, len(u_pts), 16):
        us = u_pts[i0:i0 + 16]
        uws = u_wts[i0:i0 + 16]
        U, P = np.meshgrid(us, p_pts, indexing="ij")
        UW, PW = np.meshgrid(uws, p_wts, indexing="ij")
        zx = 1.0 + U * np.cos(P)
        zy = U * np.sin(P)
        r_abs = np.hypot(zx, zy)
        mask = r_abs > TAU1
        if not np.any(mask):
            continue
        zxm = zx[mask]
        zym = zy[mask]
        dA = (U * UW * PW)[mask]  # u du dpsi

        # Also check normalization int K_0(zeta) dA == 1
        K0 = eval_K_on_circle(zxm, zym, np.array([0.0 + 0.0j]))[:, 0]
        norm_check += 2.0 * float(np.sum(K0 * dA))

        I_z = compute_w_integral_of_K2(zxm, zym, n_theta=n_theta_w)
        rho_z = rho_fn(r_abs[mask])
        S_total += 2.0 * float(np.sum((I_z / rho_z) * dA))

    return S_total, norm_check


def main():
    t0 = time.time()
    print("=" * 72, flush=True)
    print("PART 5 (OPTIONAL): Theorem 14 (Appendix B) — Computing S from Table 1", flush=True)
    print("=" * 72, flush=True)
    print(f"e = {E_VAL}, t_C = {TC:.10f}, tau_1 = {TAU1}, tau_0 = {TAU0:.10f}", flush=True)
    for label, nr1, nr2, nphi in [
        ("Coarse", 60, 50, 90),
        ("Medium", 100, 80, 140),
        ("Fine  ", 140, 110, 200),
    ]:
        ts = time.time()
        S_val, norm = compute_S(n_r_inner=nr1, n_r_outer=nr2, n_phi=nphi, n_theta_w=48)
        print(f"  {label} ({nr1}+{nr2} x {nphi}): S = {S_val:.8f} (< 1: {S_val < 1.0}), norm int K_0 dA = {norm:.8f} ({time.time()-ts:.2f}s)", flush=True)
    print(f"Total time: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
