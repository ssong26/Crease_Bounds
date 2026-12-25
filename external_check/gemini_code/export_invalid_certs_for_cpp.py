"""
Export the three invalid certificates for full C++ verifier negative testing:
1. invalid_076_lam759.bin   : certificate_076.json with lam = 759/1000
2. invalid_069_lam689.bin   : certificate_069_no_overhang.json with lam = 689/1000
3. invalid_076_G2_shift.bin : certificate_076.json with G2[7,8,1] shifted by -0.05
"""

import json
import struct
import tempfile
from pathlib import Path
import numpy as np

from part3a_rigorous_stable import RigorousCertificate, DATA_DIR


OUT_DIR = Path(__file__).resolve().parent


def export_rc(rc: RigorousCertificate, no_overhang: bool, out_name: str):
    out_path = OUT_DIR / out_name
    with open(out_path, "wb") as f:
        f.write(struct.pack("<7i", int(no_overhang), rc.nt_c, rc.nh_c, rc.ne_c, rc.it0, rc.ih0, rc.ie0))
        for iv_s in (rc.lam, rc.inv_lam, rc.K, rc.gamma):
            f.write(struct.pack("<2d", float(iv_s.lo), float(iv_s.hi)))
        f.write(rc.kt.astype("<f8").tobytes())
        f.write(rc.kh.astype("<f8").tobytes())
        f.write(rc.ke.astype("<f8").tobytes())
        for plist in (rc.idt_p, rc.idh_p, rc.ide_p):
            for cell_p in plist:
                for iv_p in cell_p:
                    f.write(struct.pack("<2d", float(iv_p.lo), float(iv_p.hi)))
        f.write(np.ascontiguousarray(rc.P3_lo, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.P3_hi, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.P2_lo, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.P2_hi, dtype="<f8").tobytes())
        f.write(np.ascontiguousarray(rc.C_p_raw, dtype="<f8").tobytes())
    print(f"Exported {out_path} ({out_path.stat().st_size} bytes)")


def make_invalid(json_name, no_overhang, out_name, lam_override=None, perturb=None):
    with open(DATA_DIR / json_name) as f:
        raw = json.load(f)
    if lam_override is not None:
        raw["lam"] = lam_override
    if perturb is not None:
        key, i, j, e, delta = perturb
        raw["f"][key][i][j][e] -= int(delta * raw["scale"])
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump(raw, tf)
        tmp_path = Path(tf.name)
    try:
        rc = RigorousCertificate(tmp_path, no_overhang=no_overhang)
        export_rc(rc, no_overhang, out_name)
    finally:
        tmp_path.unlink(missing_ok=True)


if __name__ == "__main__":
    make_invalid("certificate_076.json", False, "invalid_076_lam759.bin", lam_override="759/1000")
    make_invalid("certificate_069_no_overhang.json", True, "invalid_069_lam689.bin", lam_override="689/1000")
    make_invalid("certificate_076.json", False, "invalid_076_G2_shift.bin", perturb=("G2", 7, 8, 1, 0.05))
