"""
Export exact-rational-preprocessed double-knot B-spline cell transformation
matrices and exact float64 coefficients of crease_map.npz for C++ Part 3B.
"""

import struct
from pathlib import Path
import numpy as np

from part3b_rigorous_crease import RigorousCrease


OUT_DIR = Path(__file__).resolve().parent


def main():
    rc = RigorousCrease()
    out_path = OUT_DIR / "crease_polys.bin"
    with open(out_path, "wb") as f:
        f.write(struct.pack("<2i", rc.ns_c, rc.nt_c))
        f.write(struct.pack("<d", rc.h_val))
        f.write(rc.sk.astype("<f8").tobytes())
        f.write(rc.tk.astype("<f8").tobytes())
        f.write(np.ascontiguousarray(rc.c1, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.c2_orig, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.Ts_lo, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.Ts_hi, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.Ty_lo, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.Ty_hi, dtype="<f8").tobytes())
        for plist in (rc.ids_p, rc.idy_p):
            for cell_p in plist:
                for iv_p in cell_p:
                    f.write(struct.pack("<2d", float(iv_p.lo), float(iv_p.hi)))
    print(f"Exported {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
