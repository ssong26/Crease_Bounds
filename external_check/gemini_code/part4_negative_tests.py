"""
Part 4: Negative tests verifying that our floating-point and rigorous verifiers
detect invalid certificates and parameter values.

Tests:
1. Smaller lambda with the same stable-side coefficients:
   - certificate_076.json evaluated at lambda = 0.75 (and 0.759)
   - certificate_069_no_overhang.json evaluated at lambda = 0.68 (and 0.689)
   Both floating-point (finds negative eigenvalue) and rigorous (Region 2 / Region 1 fails).
2. Perturbing a single spline coefficient in certificate_076.json:
   - Shift one coefficient of G2 (or q) noticeably -> negative eigenvalue found and rigorous check fails.
3. Larger lambda for the crease (Proposition 12):
   - Evaluate lam^4 A + B at lambda = 0.64741 and lambda = 0.6475 -> strictly positive (fails).
4. Perturbing a single coefficient of the crease map (c1):
   - Shift c1[36, 10] by +0.05 -> J < 0.988 and/or lam^4 A + B > 0 at lambda = 0.6474.
"""

import json
import tempfile
from pathlib import Path
import numpy as np

from part1_fp_stable import Certificate, DATA_DIR
from part2_fp_crease import CreaseMap
from part3a_rigorous_stable import RigorousCertificate


def test_smaller_lambda():
    print("=" * 72)
    print("NEGATIVE TEST 1: Smaller lambda with same stable-side coefficients")
    print("=" * 72)
    for fn, nh, test_lams in [
        ("certificate_076.json", False, ["759/1000", "75/100"]),
        ("certificate_069_no_overhang.json", True, ["689/1000", "68/100"]),
    ]:
        with open(DATA_DIR / fn) as f:
            raw = json.load(f)
        for lam_str in test_lams:
            mod = dict(raw)
            mod["lam"] = lam_str
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
                json.dump(mod, tf)
                tmp_path = Path(tf.name)
            try:
                c = Certificate(tmp_path, no_overhang=nh)
                h_max = 101.0 / 64.0 if nh else 4.0
                ts = np.linspace(-2.5, 1.5, 40)
                hs = np.linspace(0.0, h_max, 30)
                es = np.linspace(-c.lam, 2.5, 20)
                T, H, E = np.meshgrid(ts, hs, es, indexing="ij")
                eigs = c.min_eig(T.ravel(), H.ravel(), E.ravel())
                idx = int(np.argmin(eigs))
                print(
                    f"  {fn} at lam={lam_str}: FP min eig = {eigs[idx]:+.6e} "
                    f"at (tau={T.ravel()[idx]:.3f}, theta={H.ravel()[idx]:.3f}, e={E.ravel()[idx]:.3f})"
                )
                # Rigorous Region 2 origin test
                rc = RigorousCertificate(tmp_path, no_overhang=nh)
                ok2, info2 = rc.verify_region2_origin(eps=2.0 ** -16)
                print(
                    f"    Rigorous Region 2 (origin): {'PASS' if ok2 else 'FAIL'} "
                    f"(octant mid min-eigs: {[round(x[1], 5) for x in info2]})"
                )
            finally:
                tmp_path.unlink(missing_ok=True)


def test_perturbed_stable_coeff():
    print("\n" + "=" * 72)
    print("NEGATIVE TEST 2: Perturb one spline coefficient in certificate_076.json")
    print("=" * 72)
    with open(DATA_DIR / "certificate_076.json") as f:
        raw = json.load(f)

    # Perturb G2[7, 8, 1] (a single coefficient near the origin) by -0.05 * scale
    mod = json.loads(json.dumps(raw))
    delta = int(0.05 * mod["scale"])
    mod["f"]["G2"][7][8][1] -= delta
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump(mod, tf)
        tmp_path = Path(tf.name)
    try:
        c = Certificate(tmp_path, no_overhang=False)
        ts = np.linspace(-1.0, 1.0, 40)
        hs = np.linspace(0.0, 2.0, 30)
        es = np.linspace(-0.76, 1.5, 20)
        T, H, E = np.meshgrid(ts, hs, es, indexing="ij")
        eigs = c.min_eig(T.ravel(), H.ravel(), E.ravel())
        idx = int(np.argmin(eigs))
        print(
            f"  Perturbed G2[7,8,1] by -0.05: FP min eig = {eigs[idx]:+.6e} "
            f"at (tau={T.ravel()[idx]:.3f}, theta={H.ravel()[idx]:.3f}, e={E.ravel()[idx]:.3f})"
        )
        rc = RigorousCertificate(tmp_path, no_overhang=False)
        ok2, info2 = rc.verify_region2_origin(eps=2.0 ** -16)
        print(
            f"    Rigorous Region 2 (origin): {'PASS' if ok2 else 'FAIL'} "
            f"(octant mid min-eigs: {[round(x[1], 5) for x in info2]})"
        )
    finally:
        tmp_path.unlink(missing_ok=True)


def test_crease_negative():
    print("\n" + "=" * 72)
    print("NEGATIVE TEST 3: Larger lambda and perturbed coefficient for Proposition 12")
    print("=" * 72)
    cm = CreaseMap()
    cm.solve_area_k(nq=12)
    A, B, _ = cm.compute_A_B(nq=12)
    for lam in [0.6474, 0.64741, 0.6475]:
        val = (lam ** 4) * A + B
        status = "NEGATIVE (unstable)" if val < 0 else "POSITIVE (fails instability bound)"
        print(f"  lam = {lam:.5f}: lam^4 A + B = {val:+.10e} -> {status}")

    # Perturb one coefficient of c1 noticeably: c1[36, 10] += 0.05
    cm2 = CreaseMap()
    cm2.c1[36, 10] += 0.05
    k_star, _, _, _ = cm2.solve_area_k(nq=12)
    A2, B2, _ = cm2.compute_A_B(nq=12)
    val2 = (0.6474 ** 4) * A2 + B2
    # Check min J
    min_J = np.inf
    for is_c in range(cm2.ns_cells):
        s_pts = np.linspace(cm2.sk[is_c], cm2.sk[is_c + 1], 15)
        for it in range(cm2.nt_cells):
            y_pts = np.linspace(cm2.tk[it], cm2.tk[it + 1], 15)
            _, _, _, _, J, _ = cm2.eval_F_and_J(is_c, it, s_pts, y_pts)
            min_J = min(min_J, float(np.min(J)))
    print(f"  Perturbed c1[36,10] += 0.05: k* = {k_star:.8f}, A = {A2:.6f}, B = {B2:.6f}")
    print(f"    lam^4 A + B (at 0.6474) = {val2:+.6e} ({'FAILS (<0)' if val2 >= 0 else 'still <0'}), min J = {min_J:.6f} ({'FAILS >=0.988' if min_J < 0.988 else 'ok'})")


if __name__ == "__main__":
    test_smaller_lambda()
    test_perturbed_stable_coeff()
    test_crease_negative()
