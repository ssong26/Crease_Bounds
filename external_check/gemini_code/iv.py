"""
Self-contained vectorized rigorous interval arithmetic in pure NumPy
with outward rounding via np.nextafter (IEEE 754 binary64).

Elementary functions (exp, sin, cos) are computed from Taylor series with
rigorous Lagrange remainder bounds so no trust in libm rounding is required.
Also provides rigorous interval LDL^T positive-definiteness certification.
"""

from fractions import Fraction
import numpy as np


# Rigorous enclosures of mathematical constants (verified to > 53 bits):
# pi = 3.14159265358979323846264338327950288...
PI_LO = np.float64(3.141592653589793115997963468544185161590576171875)
PI_HI = np.nextafter(PI_LO, np.inf)
HALF_PI_LO = np.float64(1.5707963267948965579989817342720925807952880859375)
HALF_PI_HI = np.nextafter(HALF_PI_LO, np.inf)
TWO_PI_LO = np.float64(6.28318530717958623199592693708837032318115234375)
TWO_PI_HI = np.nextafter(TWO_PI_LO, np.inf)
# ln(2) = 0.693147180559945309417232121458176568...
LN2_LO = np.float64(0.69314718055994528622676398299518041312694549560546875)
LN2_HI = np.nextafter(LN2_LO, np.inf)


def dn(x):
    """Round array/scalar down by 1 ULP."""
    return np.nextafter(x, -np.inf)


def up(x):
    """Round array/scalar up by 1 ULP."""
    return np.nextafter(x, np.inf)


def frac_to_iv(q: Fraction):
    """Convert exact Python Fraction to rigorous tight float64 interval [lo, hi]."""
    val = float(q)
    # Compare exact Fraction(val) with q
    fv = Fraction(val)
    if fv == q:
        return Iv(np.float64(val), np.float64(val))
    elif fv < q:
        return Iv(np.float64(val), np.nextafter(np.float64(val), np.inf))
    else:
        return Iv(np.nextafter(np.float64(val), -np.inf), np.float64(val))


class Iv:
    """Vectorized interval [lo, hi] with outward rounding on all operations."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=np.float64)
        if hi is None:
            self.hi = self.lo.copy()
        else:
            self.hi = np.asarray(hi, dtype=np.float64)

    @staticmethod
    def ensure(x):
        if isinstance(x, Iv):
            return x
        a = np.asarray(x, dtype=np.float64)
        return Iv(a, a)

    def mid(self):
        return 0.5 * (self.lo + self.hi)

    def rad(self):
        # Upper bound on radius: up((hi - lo) * 0.5)
        return up(up(self.hi - self.lo) * 0.5)

    def abs_max(self):
        return np.maximum(np.abs(self.lo), np.abs(self.hi))

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __add__(self, other):
        if not isinstance(other, (Iv, int, float, np.number, np.ndarray)):
            return NotImplemented
        o = Iv.ensure(other)
        return Iv(dn(self.lo + o.lo), up(self.hi + o.hi))

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if not isinstance(other, (Iv, int, float, np.number, np.ndarray)):
            return NotImplemented
        o = Iv.ensure(other)
        return Iv(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __rsub__(self, other):
        if not isinstance(other, (Iv, int, float, np.number, np.ndarray)):
            return NotImplemented
        o = Iv.ensure(other)
        return Iv(dn(o.lo - self.hi), up(o.hi - self.lo))

    def __mul__(self, other):
        if not isinstance(other, (Iv, int, float, np.number, np.ndarray)):
            return NotImplemented
        o = Iv.ensure(other)
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return Iv(dn(lo), up(hi))

    def __rmul__(self, other):
        return self.__mul__(other)

    def sqr(self):
        """Tighter enclosure of x^2."""
        p1 = self.lo * self.lo
        p2 = self.hi * self.hi
        hi = up(np.maximum(p1, p2))
        spans_zero = (self.lo <= 0.0) & (self.hi >= 0.0)
        lo = np.where(spans_zero, 0.0, dn(np.minimum(p1, p2)))
        return Iv(lo, hi)

    def __truediv__(self, other):
        o = Iv.ensure(other)
        if np.any((o.lo <= 0.0) & (o.hi >= 0.0)):
            raise ZeroDivisionError("Interval division by interval containing 0")
        inv_lo = dn(1.0 / o.hi)
        inv_hi = up(1.0 / o.lo)
        return self * Iv(inv_lo, inv_hi)

    def __rtruediv__(self, other):
        return Iv.ensure(other).__truediv__(self)

    def sqrt(self):
        if np.any(self.lo < 0.0):
            raise ValueError("Interval sqrt of negative number")
        return Iv(np.maximum(0.0, dn(np.sqrt(self.lo))), up(np.sqrt(self.hi)))

    def hull(self, other):
        o = Iv.ensure(other)
        return Iv(np.minimum(self.lo, o.lo), np.maximum(self.hi, o.hi))


def iv_exp_scalar_or_array(x: Iv) -> Iv:
    """
    Rigorous enclosure of exp(x) for interval array x using monotonicity of exp,
    range reduction x = k*ln(2) + r (|r| <= 0.5), and degree-18 Taylor series
    with Lagrange remainder bound.
    """
    x = Iv.ensure(x)

    def exp_pt(v):
        # Enclose exp(v) for exact float64 array v
        k = np.rint(v / LN2_LO)
        # r = v - k * [LN2_LO, LN2_HI]
        r = Iv(v, v) - Iv(k, k) * Iv(LN2_LO, LN2_HI)
        # Taylor series sum_{n=0}^{N} r^n / n!, N = 18
        # Remainder: |r|^{19} / 19! * exp(|r|)
        # Since |r| <= 0.4, exp(|r|) < 1.5
        s = Iv(np.ones_like(v), np.ones_like(v))
        term = Iv(np.ones_like(v), np.ones_like(v))
        for n in range(1, 19):
            term = term * r / float(n)
            s = s + term
        rmax = r.abs_max()
        # 19! = 121645100408832000; exp(rmax) <= 2.0 for rmax <= 0.69
        rem = up((rmax ** 19) * 2.0 / 121645100408832000.0)
        s = Iv(dn(s.lo - rem), up(s.hi + rem))
        # Multiply by 2^k (exact in IEEE 754 for normal exponents!)
        scale = np.ldexp(np.ones_like(v), k.astype(np.int64))
        return Iv(s.lo * scale, s.hi * scale)

    lo_iv = exp_pt(x.lo)
    hi_iv = exp_pt(x.hi)
    return Iv(lo_iv.lo, hi_iv.hi)


def _sin_cos_reduced(r: Iv):
    """
    Rigorous sin(r) and cos(r) for |r| <= pi/4 + 0.05 using degree-17/18 Taylor series.
    """
    r2 = r.sqr()
    # cos(r) = sum_{k=0}^{9} (-1)^k r^{2k} / (2k)!
    # sin(r) = r * sum_{k=0}^{8} (-1)^k r^{2k} / (2k+1)!
    c = Iv(np.ones_like(r.lo), np.ones_like(r.lo))
    s = Iv(np.ones_like(r.lo), np.ones_like(r.lo))
    t_c = Iv(np.ones_like(r.lo), np.ones_like(r.lo))
    t_s = Iv(np.ones_like(r.lo), np.ones_like(r.lo))
    for k in range(1, 10):
        t_c = -t_c * r2 / float((2 * k - 1) * (2 * k))
        c = c + t_c
        if k <= 8:
            t_s = -t_s * r2 / float((2 * k) * (2 * k + 1))
            s = s + t_s
    s = r * s
    rmax = r.abs_max()
    # Remainders: |r|^{20}/20! for cos, |r|^{19}/19! for sin
    rem_c = up((rmax ** 20) / 2432902008176640000.0)
    rem_s = up((rmax ** 19) / 121645100408832000.0)
    c = Iv(np.maximum(-1.0, dn(c.lo - rem_c)), np.minimum(1.0, up(c.hi + rem_c)))
    s = Iv(np.maximum(-1.0, dn(s.lo - rem_s)), np.minimum(1.0, up(s.hi + rem_s)))
    return s, c


def _sin_cos_pt(v):
    """Rigorous sin(v), cos(v) at exact float64 array v via quadrant reduction."""
    v = np.asarray(v, dtype=np.float64)
    q = np.rint(v / HALF_PI_LO).astype(np.int64)
    r = Iv(v, v) - Iv(q.astype(np.float64), q.astype(np.float64)) * Iv(HALF_PI_LO, HALF_PI_HI)
    sr, cr = _sin_cos_reduced(r)
    qmod = q & 3
    # qmod == 0: (sr, cr)
    # qmod == 1: (cr, -sr)
    # qmod == 2: (-sr, -cr)
    # qmod == 3: (-cr, sr)
    s_lo = np.where(qmod == 0, sr.lo, np.where(qmod == 1, cr.lo, np.where(qmod == 2, -sr.hi, -cr.hi)))
    s_hi = np.where(qmod == 0, sr.hi, np.where(qmod == 1, cr.hi, np.where(qmod == 2, -sr.lo, -cr.lo)))
    c_lo = np.where(qmod == 0, cr.lo, np.where(qmod == 1, -sr.hi, np.where(qmod == 2, -cr.hi, sr.lo)))
    c_hi = np.where(qmod == 0, cr.hi, np.where(qmod == 1, -sr.lo, np.where(qmod == 2, -cr.lo, sr.hi)))
    return Iv(s_lo, s_hi), Iv(c_lo, c_hi)


def iv_cos(x: Iv) -> Iv:
    """Rigorous enclosure of cos(x) for interval array x."""
    x = Iv.ensure(x)
    _, c_lo_end = _sin_cos_pt(x.lo)
    _, c_hi_end = _sin_cos_pt(x.hi)
    lo = np.minimum(c_lo_end.lo, c_hi_end.lo)
    hi = np.maximum(c_lo_end.hi, c_hi_end.hi)

    # Check if x contains any multiple of pi:
    # Even multiples 2*k*pi -> cos = +1; odd multiples (2k+1)*pi -> cos = -1
    # k_even: ceil(x.lo / (2*pi)) <= floor(x.hi / (2*pi)) (use conservative outward bounds)
    k_lo_even = np.ceil(dn(x.lo / TWO_PI_HI))
    k_hi_even = np.floor(up(x.hi / TWO_PI_LO))
    has_max = k_lo_even <= k_hi_even

    # Odd multiples: x - pi contains even multiple of pi
    xm_lo = dn(x.lo - PI_HI)
    xm_hi = up(x.hi - PI_LO)
    k_lo_odd = np.ceil(dn(xm_lo / TWO_PI_HI))
    k_hi_odd = np.floor(up(xm_hi / TWO_PI_LO))
    has_min = k_lo_odd <= k_hi_odd

    lo = np.where(has_min, -1.0, lo)
    hi = np.where(has_max, 1.0, hi)
    return Iv(lo, hi)


def iv_sin(x: Iv) -> Iv:
    """Rigorous enclosure of sin(x) = cos(x - pi/2)."""
    x = Iv.ensure(x)
    return iv_cos(x - Iv(HALF_PI_LO, HALF_PI_HI))


def _ldlt_on_intervals(A_lo, A_hi):
    """
    Core rigorous interval LDL^T on a batch of symmetric interval matrices [A_lo, A_hi]
    of shape (B, n, n). By the Fundamental Theorem of Interval Arithmetic and
    Sylvester's criterion, if all pivot lower bounds are strictly positive, every
    real symmetric matrix A in [A_lo, A_hi] is strictly positive definite.
    """
    B, n, _ = A_lo.shape
    A_lo = A_lo.copy()
    A_hi = A_hi.copy()
    ok = np.ones(B, dtype=bool)
    for k in range(n):
        dk_lo = A_lo[:, k, k]
        dk_hi = A_hi[:, k, k]
        ok &= (dk_lo > 0.0) & np.isfinite(dk_lo) & np.isfinite(dk_hi)
        if not np.any(ok):
            return ok
        pk_lo = np.where(ok, dk_lo, 1.0)
        pk_hi = np.where(ok, dk_hi, 1.0)
        inv_d = Iv(dn(1.0 / pk_hi), up(1.0 / pk_lo))

        for i in range(k + 1, n):
            aik = Iv(A_lo[:, i, k], A_hi[:, i, k])
            lik = aik * inv_d
            for j in range(k + 1, i + 1):
                ajk = Iv(A_lo[:, j, k], A_hi[:, j, k])
                upd = lik * ajk
                A_lo[:, i, j] = dn(A_lo[:, i, j] - upd.hi)
                A_hi[:, i, j] = up(A_hi[:, i, j] - upd.lo)
    return ok


def _rump_precond_pd(M_lo, M_hi):
    """
    Rigorous Rump preconditioned Gershgorin positive-definiteness test for a batch
    of symmetric interval matrices [M_lo, M_hi] of shape (B, n, n).
    Computes approximate inverse Cholesky factor Rc of Mc = mid(M) (untrusted),
    then rigorously encloses G = Rc^T * [M_lo, M_hi] * Rc and checks strict
    diagonal dominance (Gershgorin). If G is strictly diagonally dominant with
    G_ii.lo > 0, then G is PD, which rigorously proves Rc is nonsingular and
    every symmetric A in [M_lo, M_hi] is strictly PD.
    """
    B, n, _ = M_lo.shape
    Mc = 0.5 * (M_lo + M_hi)
    R = np.maximum(up(M_hi - Mc), up(Mc - M_lo))
    ok = np.zeros(B, dtype=bool)

    # Compute approximate Cholesky inverse in batch where possible
    Rc = np.zeros((B, n, n), dtype=np.float64)
    valid = np.zeros(B, dtype=bool)
    for b in range(B):
        try:
            L = np.linalg.cholesky(Mc[b])
            Rc[b] = np.linalg.inv(L.T)
            valid[b] = True
        except np.linalg.LinAlgError:
            pass
    if not np.any(valid):
        return ok

    idx = np.where(valid)[0]
    Bv = len(idx)
    Mc_v = Mc[idx]
    R_v = R[idx]
    Rc_v = Rc[idx]
    aRc_v = np.abs(Rc_v)

    # Rigorous T = Mc_v @ Rc_v
    T_lo = np.zeros((Bv, n, n), dtype=np.float64)
    T_hi = np.zeros((Bv, n, n), dtype=np.float64)
    for i in range(n):
        for j in range(n):
            acc_lo = np.zeros(Bv, dtype=np.float64)
            acc_hi = np.zeros(Bv, dtype=np.float64)
            for k in range(n):
                p = Mc_v[:, i, k] * Rc_v[:, k, j]
                acc_lo = dn(acc_lo + dn(p))
                acc_hi = up(acc_hi + up(p))
            T_lo[:, i, j] = acc_lo
            T_hi[:, i, j] = acc_hi

    # Rigorous G = Rc_v^T @ T
    G_lo = np.zeros((Bv, n, n), dtype=np.float64)
    G_hi = np.zeros((Bv, n, n), dtype=np.float64)
    for i in range(n):
        for j in range(n):
            acc_lo = np.zeros(Bv, dtype=np.float64)
            acc_hi = np.zeros(Bv, dtype=np.float64)
            for k in range(n):
                r = Rc_v[:, k, i]
                p1 = r * T_lo[:, k, j]
                p2 = r * T_hi[:, k, j]
                acc_lo = dn(acc_lo + dn(np.minimum(p1, p2)))
                acc_hi = up(acc_hi + up(np.maximum(p1, p2)))
            G_lo[:, i, j] = acc_lo
            G_hi[:, i, j] = acc_hi

    # Rigorous E = |Rc_v|^T @ R_v @ |Rc_v| (rounded up)
    E1 = np.zeros((Bv, n, n), dtype=np.float64)
    for i in range(n):
        for j in range(n):
            s = np.zeros(Bv, dtype=np.float64)
            for k in range(n):
                s = up(s + up(R_v[:, i, k] * aRc_v[:, k, j]))
            E1[:, i, j] = s
    E = np.zeros((Bv, n, n), dtype=np.float64)
    for i in range(n):
        for j in range(n):
            s = np.zeros(Bv, dtype=np.float64)
            for k in range(n):
                s = up(s + up(aRc_v[:, k, i] * E1[:, k, j]))
            E[:, i, j] = s

    G_lo = dn(G_lo - E)
    G_hi = up(G_hi + E)

    # Gershgorin diagonal dominance check
    abs_G = np.maximum(np.abs(G_lo), np.abs(G_hi))
    ok_v = np.ones(Bv, dtype=bool)
    for i in range(n):
        row_sum = np.zeros(Bv, dtype=np.float64)
        for j in range(n):
            if j != i:
                row_sum = up(row_sum + abs_G[:, i, j])
        ok_v &= (G_lo[:, i, i] > row_sum) & np.isfinite(G_lo[:, i, i]) & np.isfinite(row_sum)

    ok[idx] = ok_v
    return ok


def interval_ldlt_pd(M_lo, M_hi):
    """
    Vectorized rigorous check of positive definiteness for a batch of symmetric
    n x n interval matrices [M_lo, M_hi] of shape (B, n, n).

    First runs direct interval LDL^T on [M_lo, M_hi]. For any matrices that fail
    due to wrapping or pivot order, falls back to Rump's preconditioned Gershgorin
    check. Either test succeeding is a 100% rigorous proof of positive definiteness.
    """
    ok = _ldlt_on_intervals(M_lo, M_hi)
    if np.all(ok):
        return ok

    rem = ~ok
    ok_rem = _rump_precond_pd(M_lo[rem], M_hi[rem])
    ok[rem] = ok_rem
    return ok
