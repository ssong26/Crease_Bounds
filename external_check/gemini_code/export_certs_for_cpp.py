"""
Export exact-rational-preprocessed cell polynomial intervals from
certificate_076.json and certificate_069_no_overhang.json to compact binary files
for the C++ OpenMP rigorous verifier (part3a_rigorous_stable.cpp).
"""

import struct
from pathlib import Path
import numpy as np

from part3a_rigorous_stable import RigorousCertificate, DATA_DIR


OUT_DIR = Path(__file__).resolve().parent


def export_cert(json_name, no_overhang, out_name):
    rc = RigorousCertificate(DATA_DIR / json_name, no_overhang=no_overhang)
    out_path = OUT_DIR / out_name
    with open(out_path, "wb") as f:
        # Header: no_overhang (int32), nt_c, nh_c, ne_c, it0, ih0, ie0
        f.write(struct.pack("<7i", int(no_overhang), rc.nt_c, rc.nh_c, rc.ne_c, rc.it0, rc.ih0, rc.ie0))
        # Scalar intervals: lam, inv_lam, K, gamma (each lo, hi float64)
        for iv_s in (rc.lam, rc.inv_lam, rc.K, rc.gamma):
            f.write(struct.pack("<2d", float(iv_s.lo), float(iv_s.hi)))
        # Nodes kt, kh, ke (exact dyadic float64)
        f.write(rc.kt.astype("<f8").tobytes())
        f.write(rc.kh.astype("<f8").tobytes())
        f.write(rc.ke.astype("<f8").tobytes())
        # Inverse cell widths powers 0..3 (lo, hi)
        for plist in (rc.idt_p, rc.idh_p, rc.ide_p):
            for cell_p in plist:
                for iv_p in cell_p:
                    f.write(struct.pack("<2d", float(iv_p.lo), float(iv_p.hi)))
        # Polynomial arrays P3_lo, P3_hi: shape (nt_c, nh_c, ne_c, 6, 4, 4, 4)
        f.write(np.ascontiguousarray(rc.P3_lo, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.P3_hi, dtype="<f8").tobytes())
        # Polynomial arrays P2_lo, P2_hi: shape (nt_c, nh_c, 2, 4, 4)
        f.write(np.ascontiguousarray(rc.P2_lo, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.P2_hi, dtype="<f8").tobytes())
        # Raw p coefficients for exact 0 check near origin: shape (16, 17)
        f.write(np.ascontiguousarray(rc.C_p_raw, dtype="<f8").tobytes())
    print(f"Exported {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    export_cert("certificate_076.json", False, "cert_076_polys.bin")
    export_cert("certificate_069_no_overhang.json", True, "cert_069_polys.bin")
