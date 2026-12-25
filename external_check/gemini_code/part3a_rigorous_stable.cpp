/*
 * Part 3A (C++ / OpenMP): Rigorous interval-arithmetic verification of
 * Theorem 9 (lambda = 0.76, all 6 regions) and Proposition 11 (lambda = 0.69,
 * no overhang, all 4 regions).
 *
 * Compile with Visual Studio 2022 Professional (x64):
 *   cl /O2 /fp:strict /EHsc /openmp part3a_rigorous_stable.cpp
 *
 * Rigorous guarantees:
 * - Compiled with /fp:strict (strict IEEE 754 binary64, no fast-math).
 * - Outward rounding via std::nextafter on every elementary arithmetic op.
 * - Elementary functions (exp, sin, cos) computed from range-reduced Taylor
 *   series with rigorous Lagrange remainder bounds (zero trust in libm).
 * - Positive definiteness certified by direct interval LDL^T with fallback to
 *   Rump's preconditioned Gershgorin diagonal-dominance test.
 * - Region (2) (origin cube) verified via 9x9 Taylor integral-remainder form.
 * - Regions (1), (3), (4), (5), (6) verified via 1st-order Taylor corner
 *   certification using 2nd-order automatic differentiation (Jet3).
 * - Leaves 2 CPU cores free (omp_get_max_threads() - 2).
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
#include <omp.h>

static constexpr double PI_LO      = 3.141592653589793115997963468544185161590576171875;
static constexpr double PI_HI      = 3.141592653589793560087173318606801331043243408203125;
static constexpr double HALF_PI_LO = 1.5707963267948965579989817342720925807952880859375;
static constexpr double HALF_PI_HI = 1.5707963267948967800435866593034006655216217041015625;
static constexpr double TWO_PI_LO  = 6.28318530717958623199592693708837032318115234375;
static constexpr double TWO_PI_HI  = 6.28318530717958712017434663721360266208648681640625;
static constexpr double LN2_LO     = 0.69314718055994528622676398299518041312694549560546875;
static constexpr double LN2_HI     = 0.6931471805599453972490664455108344554901123046875;

inline double dn(double x) { return std::nextafter(x, -INFINITY); }
inline double up(double x) { return std::nextafter(x, INFINITY); }

struct Iv {
    double lo, hi;
    Iv() : lo(0.0), hi(0.0) {}
    Iv(double v) : lo(v), hi(v) {}
    Iv(double l, double h) : lo(l), hi(h) {}

    double mid() const { return 0.5 * (lo + hi); }
    double abs_max() const { return std::max(std::abs(lo), std::abs(hi)); }

    Iv operator-() const { return Iv(-hi, -lo); }
    Iv operator+(const Iv& o) const { return Iv(dn(lo + o.lo), up(hi + o.hi)); }
    Iv operator-(const Iv& o) const { return Iv(dn(lo - o.hi), up(hi - o.lo)); }
    Iv operator*(const Iv& o) const {
        double p1 = lo * o.lo, p2 = lo * o.hi, p3 = hi * o.lo, p4 = hi * o.hi;
        return Iv(dn(std::min({p1, p2, p3, p4})), up(std::max({p1, p2, p3, p4})));
    }
    Iv sqr() const {
        double p1 = lo * lo, p2 = hi * hi;
        double h = up(std::max(p1, p2));
        double l = (lo <= 0.0 && hi >= 0.0) ? 0.0 : dn(std::min(p1, p2));
        return Iv(l, h);
    }
    Iv operator/(const Iv& o) const {
        double ilo = dn(1.0 / o.hi);
        double ihi = up(1.0 / o.lo);
        return (*this) * Iv(ilo, ihi);
    }
};

inline Iv operator+(double a, const Iv& b) { return Iv(a) + b; }
inline Iv operator-(double a, const Iv& b) { return Iv(a) - b; }
inline Iv operator*(double a, const Iv& b) { return Iv(a) * b; }

// Rigorous Taylor-series exp(x)
static Iv exp_pt(double v) {
    double k = std::rint(v / LN2_LO);
    Iv r = Iv(v) - Iv(k) * Iv(LN2_LO, LN2_HI);
    Iv s(1.0), term(1.0);
    for (int n = 1; n <= 18; ++n) {
        term = (term * r) * Iv(dn(1.0 / n), up(1.0 / n));
        s = s + term;
    }
    double rmax = r.abs_max();
    double rp = 1.0;
    for (int i = 0; i < 19; ++i) rp = up(rp * rmax);
    double rem = up(up(rp * 2.0) / 121645100408832000.0);
    s = Iv(dn(s.lo - rem), up(s.hi + rem));
    double sc = std::ldexp(1.0, (int)k);
    return Iv(s.lo * sc, s.hi * sc);
}

inline Iv iv_exp(const Iv& x) {
    Iv a = exp_pt(x.lo);
    Iv b = exp_pt(x.hi);
    return Iv(a.lo, b.hi);
}

// Rigorous Taylor-series sin/cos
static void sin_cos_reduced(const Iv& r, Iv& s_out, Iv& c_out) {
    Iv r2 = r.sqr();
    Iv c(1.0), s(1.0), tc(1.0), ts(1.0);
    for (int k = 1; k <= 9; ++k) {
        double d_c = (double)((2 * k - 1) * (2 * k));
        tc = (-tc * r2) * Iv(dn(1.0 / d_c), up(1.0 / d_c));
        c = c + tc;
        if (k <= 8) {
            double d_s = (double)((2 * k) * (2 * k + 1));
            ts = (-ts * r2) * Iv(dn(1.0 / d_s), up(1.0 / d_s));
            s = s + ts;
        }
    }
    s = r * s;
    double rmax = r.abs_max();
    double r19 = 1.0;
    for (int i = 0; i < 19; ++i) r19 = up(r19 * rmax);
    double r20 = up(r19 * rmax);
    double rem_c = up(r20 / 2432902008176640000.0);
    double rem_s = up(r19 / 121645100408832000.0);
    c_out = Iv(std::max(-1.0, dn(c.lo - rem_c)), std::min(1.0, up(c.hi + rem_c)));
    s_out = Iv(std::max(-1.0, dn(s.lo - rem_s)), std::min(1.0, up(s.hi + rem_s)));
}

static void sin_cos_pt(double v, Iv& s_out, Iv& c_out) {
    long long q = (long long)std::rint(v / HALF_PI_LO);
    Iv r = Iv(v) - Iv((double)q) * Iv(HALF_PI_LO, HALF_PI_HI);
    Iv sr, cr;
    sin_cos_reduced(r, sr, cr);
    int qmod = (int)(q & 3LL);
    if (qmod == 0)      { s_out = sr;  c_out = cr;  }
    else if (qmod == 1) { s_out = cr;  c_out = -sr; }
    else if (qmod == 2) { s_out = -sr; c_out = -cr; }
    else                { s_out = -cr; c_out = sr;  }
}

static Iv iv_cos(const Iv& x) {
    Iv s1, c1, s2, c2;
    sin_cos_pt(x.lo, s1, c1);
    sin_cos_pt(x.hi, s2, c2);
    double lo = std::min(c1.lo, c2.lo);
    double hi = std::max(c1.hi, c2.hi);
    if (std::ceil(dn(x.lo / TWO_PI_HI)) <= std::floor(up(x.hi / TWO_PI_LO))) hi = 1.0;
    double xm_lo = dn(x.lo - PI_HI), xm_hi = up(x.hi - PI_LO);
    if (std::ceil(dn(xm_lo / TWO_PI_HI)) <= std::floor(up(xm_hi / TWO_PI_LO))) lo = -1.0;
    return Iv(lo, hi);
}

inline Iv iv_sin(const Iv& x) {
    return iv_cos(x - Iv(HALF_PI_LO, HALF_PI_HI));
}

// --- 3-variable 2nd-order Jet3 ---
struct Jet3 {
    Iv f;
    Iv g[3];
    Iv h[6]; // (00, 01, 02, 11, 12, 22)

    Jet3() = default;
    static Jet3 constant(const Iv& v) {
        Jet3 j; j.f = v; return j;
    }
    static Jet3 var(const Iv& v, int ax) {
        Jet3 j; j.f = v; j.g[ax] = Iv(1.0); return j;
    }
    Jet3 operator-() const {
        Jet3 j; j.f = -f;
        for (int i = 0; i < 3; ++i) j.g[i] = -g[i];
        for (int i = 0; i < 6; ++i) j.h[i] = -h[i];
        return j;
    }
    Jet3 operator+(const Jet3& o) const {
        Jet3 j; j.f = f + o.f;
        for (int i = 0; i < 3; ++i) j.g[i] = g[i] + o.g[i];
        for (int i = 0; i < 6; ++i) j.h[i] = h[i] + o.h[i];
        return j;
    }
    Jet3 operator-(const Jet3& o) const {
        Jet3 j; j.f = f - o.f;
        for (int i = 0; i < 3; ++i) j.g[i] = g[i] - o.g[i];
        for (int i = 0; i < 6; ++i) j.h[i] = h[i] - o.h[i];
        return j;
    }
    Jet3 operator+(const Iv& c) const { Jet3 j = *this; j.f = j.f + c; return j; }
    Jet3 operator-(const Iv& c) const { Jet3 j = *this; j.f = j.f - c; return j; }
    Jet3 operator*(const Iv& c) const {
        Jet3 j; j.f = f * c;
        for (int i = 0; i < 3; ++i) j.g[i] = g[i] * c;
        for (int i = 0; i < 6; ++i) j.h[i] = h[i] * c;
        return j;
    }
    Jet3 operator*(const Jet3& o) const {
        static constexpr int P[6][2] = {{0,0},{0,1},{0,2},{1,1},{1,2},{2,2}};
        Jet3 j;
        j.f = f * o.f;
        for (int i = 0; i < 3; ++i) j.g[i] = g[i] * o.f + f * o.g[i];
        for (int k = 0; k < 6; ++k) {
            int a = P[k][0], b = P[k][1];
            j.h[k] = h[k] * o.f + g[a] * o.g[b] + g[b] * o.g[a] + f * o.h[k];
        }
        return j;
    }
    Jet3 sqr() const {
        static constexpr int P[6][2] = {{0,0},{0,1},{0,2},{1,1},{1,2},{2,2}};
        Jet3 j;
        j.f = f.sqr();
        Iv tf = 2.0 * f;
        for (int i = 0; i < 3; ++i) j.g[i] = tf * g[i];
        for (int k = 0; k < 6; ++k) {
            int a = P[k][0], b = P[k][1];
            j.h[k] = tf * h[k] + (a == b ? 2.0 * g[a].sqr() : 2.0 * (g[a] * g[b]));
        }
        return j;
    }
};

inline Jet3 operator*(double c, const Jet3& j) { return j * Iv(c); }
inline Jet3 operator-(double c, const Jet3& j) { Jet3 r = -j; r.f = Iv(c) + r.f; return r; }

static Jet3 jet_exp(const Jet3& x) {
    static constexpr int P[6][2] = {{0,0},{0,1},{0,2},{1,1},{1,2},{2,2}};
    Iv ef = iv_exp(x.f);
    Jet3 j; j.f = ef;
    for (int i = 0; i < 3; ++i) j.g[i] = ef * x.g[i];
    for (int k = 0; k < 6; ++k) {
        int a = P[k][0], b = P[k][1];
        j.h[k] = ef * (x.h[k] + (a == b ? x.g[a].sqr() : x.g[a] * x.g[b]));
    }
    return j;
}

static Jet3 jet_cos(const Jet3& x) {
    static constexpr int P[6][2] = {{0,0},{0,1},{0,2},{1,1},{1,2},{2,2}};
    Iv cf = iv_cos(x.f);
    Iv nsf = -iv_sin(x.f);
    Iv ncf = -cf;
    Jet3 j; j.f = cf;
    for (int i = 0; i < 3; ++i) j.g[i] = nsf * x.g[i];
    for (int k = 0; k < 6; ++k) {
        int a = P[k][0], b = P[k][1];
        j.h[k] = nsf * x.h[k] + ncf * (a == b ? x.g[a].sqr() : x.g[a] * x.g[b]);
    }
    return j;
}

// --- Rigorous PD certification (direct interval LDL^T + Rump preconditioned Gershgorin) ---
template <int N>
static bool ldlt_direct(const Iv M[N][N]) {
    Iv A[N][N];
    for (int i = 0; i < N; ++i)
        for (int j = 0; j <= i; ++j)
            A[i][j] = M[i][j];

    for (int k = 0; k < N; ++k) {
        if (!(A[k][k].lo > 0.0) || !std::isfinite(A[k][k].lo) || !std::isfinite(A[k][k].hi))
            return false;
        Iv inv_d(dn(1.0 / A[k][k].hi), up(1.0 / A[k][k].lo));
        for (int i = k + 1; i < N; ++i) {
            Iv lik = A[i][k] * inv_d;
            for (int j = k + 1; j <= i; ++j) {
                Iv upd = lik * A[j][k];
                A[i][j] = Iv(dn(A[i][j].lo - upd.hi), up(A[i][j].hi - upd.lo));
            }
        }
    }
    return true;
}

template <int N>
static bool rump_precond_pd(const Iv M[N][N]) {
    double Mc[N][N], R[N][N];
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            double m = 0.5 * (M[i][j].lo + M[i][j].hi);
            Mc[i][j] = m;
            R[i][j] = std::max(up(M[i][j].hi - m), up(m - M[i][j].lo));
        }
    }
    // Untrusted approximate Cholesky L of Mc
    double L[N][N] = {};
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j <= i; ++j) {
            double s = Mc[i][j];
            for (int k = 0; k < j; ++k) s -= L[i][k] * L[j][k];
            if (i == j) {
                if (!(s > 0.0)) return false;
                L[i][i] = std::sqrt(s);
            } else {
                L[i][j] = s / L[j][j];
            }
        }
    }
    // Untrusted approximate Rc = L^{-T} (upper triangular)
    double Rc[N][N] = {};
    for (int i = N - 1; i >= 0; --i) {
        Rc[i][i] = 1.0 / L[i][i];
        for (int j = i + 1; j < N; ++j) {
            double s = 0.0;
            for (int k = i + 1; k <= j; ++k) s += L[k][i] * Rc[k][j];
            Rc[i][j] = -s / L[i][i];
        }
    }
    // Rigorous T = Mc * Rc
    Iv T[N][N];
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            Iv acc(0.0);
            for (int k = 0; k <= j; ++k) {
                double p = Mc[i][k] * Rc[k][j];
                acc = Iv(dn(acc.lo + dn(p)), up(acc.hi + up(p)));
            }
            T[i][j] = acc;
        }
    }
    // Rigorous G = Rc^T * T and error E = |Rc|^T * R * |Rc|
    double E1[N][N] = {};
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            double s = 0.0;
            for (int k = 0; k <= j; ++k) s = up(s + up(R[i][k] * std::abs(Rc[k][j])));
            E1[i][j] = s;
        }
    }
    Iv G[N][N];
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            Iv acc(0.0);
            double e_ij = 0.0;
            for (int k = 0; k <= i; ++k) {
                double r = Rc[k][i];
                double p1 = r * T[k][j].lo, p2 = r * T[k][j].hi;
                acc = Iv(dn(acc.lo + dn(std::min(p1, p2))), up(acc.hi + up(std::max(p1, p2))));
                e_ij = up(e_ij + up(std::abs(r) * E1[k][j]));
            }
            G[i][j] = Iv(dn(acc.lo - e_ij), up(acc.hi + e_ij));
        }
    }
    // Strict diagonal dominance (Gershgorin)
    for (int i = 0; i < N; ++i) {
        double rs = 0.0;
        for (int j = 0; j < N; ++j) {
            if (j != i) rs = up(rs + G[i][j].abs_max());
        }
        if (!(G[i][i].lo > rs) || !std::isfinite(G[i][i].lo) || !std::isfinite(rs))
            return false;
    }
    return true;
}

template <int N>
inline bool is_pd(const Iv M[N][N]) {
    return ldlt_direct<N>(M) || rump_precond_pd<N>(M);
}

// --- Certificate data ---
struct Cert {
    int no_overhang;
    int nt_c, nh_c, ne_c, it0, ih0, ie0;
    Iv lam, inv_lam, K, gamma;
    std::vector<double> kt, kh, ke;
    std::vector<std::array<Iv, 4>> idt_p, idh_p, ide_p;
    // P3[cell_idx][6][4][4][4]
    std::vector<double> P3_lo, P3_hi;
    // P2[cell2_idx][2][4][4]
    std::vector<double> P2_lo, P2_hi;
    std::vector<double> C_p_raw; // 16 x 17

    void load(const std::string& path) {
        std::ifstream f(path, std::ios::binary);
        if (!f) { std::cerr << "Cannot open " << path << "\n"; std::exit(1); }
        int hdr[7];
        f.read(reinterpret_cast<char*>(hdr), sizeof(hdr));
        no_overhang = hdr[0]; nt_c = hdr[1]; nh_c = hdr[2]; ne_c = hdr[3];
        it0 = hdr[4]; ih0 = hdr[5]; ie0 = hdr[6];
        double sc[8];
        f.read(reinterpret_cast<char*>(sc), sizeof(sc));
        lam = Iv(sc[0], sc[1]); inv_lam = Iv(sc[2], sc[3]);
        K = Iv(sc[4], sc[5]); gamma = Iv(sc[6], sc[7]);

        kt.resize(nt_c + 1); kh.resize(nh_c + 1); ke.resize(ne_c + 1);
        f.read(reinterpret_cast<char*>(kt.data()), kt.size() * sizeof(double));
        f.read(reinterpret_cast<char*>(kh.data()), kh.size() * sizeof(double));
        f.read(reinterpret_cast<char*>(ke.data()), ke.size() * sizeof(double));

        auto read_p = [&](std::vector<std::array<Iv, 4>>& dst, int n) {
            dst.resize(n);
            for (int i = 0; i < n; ++i)
                for (int p = 0; p < 4; ++p) {
                    double ab[2]; f.read(reinterpret_cast<char*>(ab), sizeof(ab));
                    dst[i][p] = Iv(ab[0], ab[1]);
                }
        };
        read_p(idt_p, nt_c); read_p(idh_p, nh_c); read_p(ide_p, ne_c);

        size_t n3 = (size_t)nt_c * nh_c * ne_c * 6 * 64;
        P3_lo.resize(n3); P3_hi.resize(n3);
        f.read(reinterpret_cast<char*>(P3_lo.data()), n3 * sizeof(double));
        f.read(reinterpret_cast<char*>(P3_hi.data()), n3 * sizeof(double));

        size_t n2 = (size_t)nt_c * nh_c * 2 * 16;
        P2_lo.resize(n2); P2_hi.resize(n2);
        f.read(reinterpret_cast<char*>(P2_lo.data()), n2 * sizeof(double));
        f.read(reinterpret_cast<char*>(P2_hi.data()), n2 * sizeof(double));

        C_p_raw.resize(16 * 17);
        f.read(reinterpret_cast<char*>(C_p_raw.data()), C_p_raw.size() * sizeof(double));
    }

    static void make_basis(const Iv& x, Iv D[4][4]) {
        Iv x2 = x.sqr(), x3 = x2 * x;
        for (int o = 0; o < 4; ++o) for (int k = 0; k < 4; ++k) D[o][k] = Iv(0.0);
        D[0][0] = Iv(1.0); D[0][1] = x; D[0][2] = x2; D[0][3] = x3;
        D[1][1] = Iv(1.0); D[1][2] = 2.0 * x; D[1][3] = 3.0 * x2;
        D[2][2] = Iv(2.0); D[2][3] = 6.0 * x;
        D[3][3] = Iv(6.0);
    }

    // Evaluate all partial derivatives (da+db+dc <= 3) of all 6 3D splines on cell (it,ih,ie)
    void eval_M_jet(
        int it, int ih, int ie,
        const Iv& tau, const Iv& theta, const Iv& e,
        bool clamp_t, bool clamp_h,
        bool use_t2, double u_t2, double u_t,
        bool use_inv_t, const Iv& s_iv,
        bool use_cos_ov, double cos_ov,
        double row0_scale,
        Jet3 M[7][7]
    ) const {
        Iv u_raw = (tau - Iv(kt[it])) * idt_p[it][1];
        Iv v_raw = (theta - Iv(kh[ih])) * idh_p[ih][1];
        Iv w_raw = (e - Iv(ke[ie])) * ide_p[ie][1];
        Iv u(std::max(0.0, u_raw.lo), std::min(1.0, u_raw.hi));
        Iv v(std::max(0.0, v_raw.lo), std::min(1.0, v_raw.hi));
        Iv w(std::max(0.0, w_raw.lo), std::min(1.0, w_raw.hi));

        Iv U[4][4], V[4][4], Wb[4][4];
        make_basis(u, U); make_basis(v, V); make_basis(w, Wb);

        // Factored 3D contraction for fi = 0..5 ("q", "W", "Z", "S1", "G1", "G2")
        // Store D3[fi][da][db][dc] for da+db+dc <= 3
        Iv D3[6][4][4][4];
        size_t cell3_base = (((size_t)it * nh_c + ih) * ne_c + ie) * 6 * 64;
        for (int fi = 0; fi < 6; ++fi) {
            const double* plo = &P3_lo[cell3_base + fi * 64];
            const double* phi = &P3_hi[cell3_base + fi * 64];
            Iv Cw[4][4][4];
            for (int dc = 0; dc < 4; ++dc) {
                for (int a = 0; a < 4; ++a) {
                    for (int b = 0; b < 4; ++b) {
                        Iv acc(0.0);
                        int base = (a * 4 + b) * 4;
                        for (int c = dc; c < 4; ++c) {
                            acc = acc + Iv(plo[base + c], phi[base + c]) * Wb[dc][c];
                        }
                        Cw[dc][a][b] = acc;
                    }
                }
            }
            for (int dc = 0; dc < 4; ++dc) {
                for (int db = 0; db < 4 - dc; ++db) {
                    Iv Cvw[4];
                    for (int a = 0; a < 4; ++a) {
                        Iv acc(0.0);
                        for (int b = db; b < 4; ++b) acc = acc + Cw[dc][a][b] * V[db][b];
                        Cvw[a] = acc;
                    }
                    Iv sc_bc = idh_p[ih][db] * ide_p[ie][dc];
                    for (int da = 0; da < 4 - db - dc; ++da) {
                        Iv acc(0.0);
                        for (int a = da; a < 4; ++a) acc = acc + Cvw[a] * U[da][a];
                        D3[fi][da][db][dc] = acc * (idt_p[it][da] * sc_bc);
                    }
                }
            }
        }

        // Factored 2D contraction for fi = 0..1 ("S2", "p")
        Iv D2[2][4][4];
        size_t cell2_base = ((size_t)it * nh_c + ih) * 2 * 16;
        for (int fi = 0; fi < 2; ++fi) {
            const double* plo = &P2_lo[cell2_base + fi * 16];
            const double* phi = &P2_hi[cell2_base + fi * 16];
            for (int db = 0; db < 4; ++db) {
                Iv Cv[4];
                for (int a = 0; a < 4; ++a) {
                    Iv acc(0.0);
                    for (int b = db; b < 4; ++b) acc = acc + Iv(plo[a * 4 + b], phi[a * 4 + b]) * V[db][b];
                    Cv[a] = acc;
                }
                for (int da = 0; da < 4 - db; ++da) {
                    Iv acc(0.0);
                    for (int a = da; a < 4; ++a) acc = acc + Cv[a] * U[da][a];
                    D2[fi][da][db] = acc * (idt_p[it][da] * idh_p[ih][db]);
                }
            }
        }

        bool act0 = !clamp_t, act1 = !clamp_h;
        auto get3 = [&](int fi, int da, int db, int dc) -> Iv {
            if (da + db + dc > 3) return Iv(0.0);
            return D3[fi][da][db][dc];
        };
        auto j3 = [&](int fi, int da, int db, int dc) -> Jet3 {
            Jet3 j;
            j.f = get3(fi, da, db, dc);
            if (act0) j.g[0] = get3(fi, da + 1, db, dc);
            if (act1) j.g[1] = get3(fi, da, db + 1, dc);
            j.g[2] = get3(fi, da, db, dc + 1);
            if (act0) j.h[0] = get3(fi, da + 2, db, dc);
            if (act0 && act1) j.h[1] = get3(fi, da + 1, db + 1, dc);
            if (act0) j.h[2] = get3(fi, da + 1, db, dc + 1);
            if (act1) j.h[3] = get3(fi, da, db + 2, dc);
            if (act1) j.h[4] = get3(fi, da, db + 1, dc + 1);
            j.h[5] = get3(fi, da, db, dc + 2);
            return j;
        };
        auto get2 = [&](int fi, int da, int db) -> Iv {
            if (da + db > 3) return Iv(0.0);
            return D2[fi][da][db];
        };
        auto j2 = [&](int fi, int da, int db) -> Jet3 {
            Jet3 j;
            j.f = get2(fi, da, db);
            if (act0) j.g[0] = get2(fi, da + 1, db);
            if (act1) j.g[1] = get2(fi, da, db + 1);
            if (act0) j.h[0] = get2(fi, da + 2, db);
            if (act0 && act1) j.h[1] = get2(fi, da + 1, db + 1);
            if (act1) j.h[3] = get2(fi, da, db + 2);
            return j;
        };

        Jet3 zj;
        Jet3 q   = j3(0, 0, 0, 0);
        Jet3 W   = j3(1, 0, 0, 0);
        Jet3 Wt  = clamp_t ? zj : j3(1, 1, 0, 0);
        Jet3 Wh  = clamp_h ? zj : j3(1, 0, 1, 0);
        Jet3 We  = j3(1, 0, 0, 1);

        Jet3 Zt  = clamp_t ? zj : j3(2, 1, 0, 0);
        Jet3 Zh  = clamp_h ? zj : j3(2, 0, 1, 0);
        Jet3 Ze  = j3(2, 0, 0, 1);

        Jet3 S1  = j3(3, 0, 0, 0);
        Jet3 S1t = clamp_t ? zj : j3(3, 1, 0, 0);
        Jet3 S1h = clamp_h ? zj : j3(3, 0, 1, 0);
        Jet3 S1e = j3(3, 0, 0, 1);

        Jet3 G1  = j3(4, 0, 0, 0);
        Jet3 G1h = clamp_h ? zj : j3(4, 0, 1, 0);
        Jet3 G1e = j3(4, 0, 0, 1);

        Jet3 G2  = j3(5, 0, 0, 0);
        Jet3 G2t = clamp_t ? zj : j3(5, 1, 0, 0);
        Jet3 G2e = j3(5, 0, 0, 1);

        Jet3 S2  = j2(0, 0, 0);
        Jet3 S2t = clamp_t ? zj : j2(0, 1, 0);
        Jet3 S2h = clamp_h ? zj : j2(0, 0, 1);
        Jet3 p   = j2(1, 0, 0);

        Jet3 e_jet = Jet3::var(e, 2);
        Jet3 ct = use_cos_ov ? Jet3::constant(Iv(cos_ov))
                             : (act1 ? jet_cos(Jet3::var(theta, 1)) : Jet3::constant(iv_cos(theta)));

        Jet3 p00 = no_overhang ? -(p * ct.sqr()) : (-3.0 * p);
        Jet3 p02 = no_overhang ? zj : (-2.0 * p);

        Jet3 m00, s0;
        if (use_inv_t) {
            Jet3 sj = Jet3::var(s_iv, 0);
            Jet3 s2 = sj.sqr();
            m00 = (q - K) * (1.0 - s2) + (ct * sj - s2) * gamma + ((W - e_jet * We) + p00) * s2;
            s0 = sj;
        } else if (use_t2) {
            m00 = (q - K) * Iv(dn(u_t2 - 1.0), up(u_t2 - 1.0)) + (ct * Iv(u_t) - Iv(1.0)) * gamma + (W - e_jet * We) + p00;
            s0 = Jet3::constant(Iv(1.0));
        } else {
            Jet3 tj = jet_exp(Jet3::var(tau, 0));
            Jet3 t2 = tj.sqr();
            m00 = (q - K) * (t2 - Iv(1.0)) + (tj * ct - Iv(1.0)) * gamma + (W - e_jet * We) + p00;
            s0 = Jet3::constant(Iv(1.0));
        }

        if (row0_scale > 0.0) {
            Iv inv_sc(dn(1.0 / row0_scale), up(1.0 / row0_scale));
            m00 = m00 * inv_sc.sqr();
            s0 = s0 * inv_sc;
        }

        for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) M[i][j] = zj;
        M[0][0] = m00;
        M[0][1] = 0.5 * (s0 * (Wh + Zt - 2.0 * G1 + e_jet * G1e));
        M[0][2] = 0.5 * (s0 * (-Wt + Zh - 2.0 * G2 + e_jet * G2e + p02));
        M[0][3] = 0.5 * (s0 * (-(q * lam) - S1 + e_jet * S1e));
        M[0][5] = 0.5 * (s0 * (Ze - S2));
        M[0][6] = 0.5 * (s0 * (-(q * inv_lam) + We));

        Jet3 vv = p + G2t - G1h;
        M[1][1] = vv; M[2][2] = vv;
        M[1][3] = -0.5 * S1h;
        M[1][4] = 0.5 * S1t;
        M[1][5] = 0.5 * (-S2h + G2e);
        M[1][6] = 0.5 * (S2t - G1e);
        M[2][3] = 0.5 * S1t;
        M[2][4] = 0.5 * S1h;
        M[2][5] = 0.5 * (S2t - G1e);
        M[2][6] = 0.5 * (S2h - G2e);

        Jet3 one_j = Jet3::constant(Iv(1.0));
        M[3][3] = one_j; M[4][4] = one_j; M[5][5] = one_j; M[6][6] = one_j;
        Jet3 qS1e = 0.5 * (q + S1e);
        M[3][6] = -qS1e;
        M[4][5] = qS1e;
    }

    bool verify_region2(double eps) const {
        struct Oct { int it, ih, ie; double t0, t1, h0, h1, e0, e1; };
        Oct octs[4] = {
            {it0 - 1, ih0, ie0 - 1, -eps, 0.0, 0.0, eps, -eps, 0.0},
            {it0 - 1, ih0, ie0,     -eps, 0.0, 0.0, eps,  0.0, eps},
            {it0,     ih0, ie0 - 1,  0.0, eps, 0.0, eps, -eps, 0.0},
            {it0,     ih0, ie0,      0.0, eps, 0.0, eps,  0.0, eps},
        };
        bool all_ok = true;
        for (int o = 0; o < 4; ++o) {
            const auto& oc = octs[o];
            // Check exact p == 0 on origin cell
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j)
                    if (C_p_raw[(oc.it + i) * 17 + (oc.ih + j)] != 0.0) return false;
            Jet3 M[7][7];
            eval_M_jet(oc.it, oc.ih, oc.ie, Iv(oc.t0, oc.t1), Iv(oc.h0, oc.h1), Iv(oc.e0, oc.e1),
                       false, false, false, 0, 0, false, Iv(0), false, 0, 0.0, M);
            Iv H[9][9];
            auto setH = [&](int i, int j, const Iv& v) { H[i][j] = v; H[j][i] = v; };
            setH(0, 0, 0.5 * M[0][0].h[0]);
            setH(0, 1, 0.5 * M[0][0].h[1]);
            setH(0, 2, 0.5 * M[0][0].h[2]);
            setH(1, 1, 0.5 * M[0][0].h[3]);
            setH(1, 2, 0.5 * M[0][0].h[4]);
            setH(2, 2, 0.5 * M[0][0].h[5]);
            for (int j = 1; j < 7; ++j)
                for (int a = 0; a < 3; ++a)
                    setH(a, 2 + j, M[0][j].g[a]);
            for (int i = 1; i < 7; ++i)
                for (int j = i; j < 7; ++j)
                    setH(2 + i, 2 + j, M[i][j].f);
            bool ok = is_pd<9>(H);
            all_ok = all_ok && ok;
        }
        return all_ok;
    }

    template <typename EvalFn>
    bool check_box_taylor1(const double b[6], const std::vector<int>& active, EvalFn&& eval_fn) const {
        static constexpr int P[6][2] = {{0,0},{0,1},{0,2},{1,1},{1,2},{2,2}};
        double c[3], r[3];
        for (int k = 0; k < 3; ++k) {
            c[k] = 0.5 * (b[2 * k] + b[2 * k + 1]);
            r[k] = std::max(up(b[2 * k + 1] - c[k]), up(c[k] - b[2 * k]));
        }
        Jet3 Jc[7][7], Jb[7][7];
        eval_fn(Iv(c[0]), Iv(c[1]), Iv(c[2]), Jc);
        eval_fn(Iv(b[0], b[1]), Iv(b[2], b[3]), Iv(b[4], b[5]), Jb);

        double E[7][7] = {};
        Iv Mc_E[7][7];
        bool act_flag[3] = {false, false, false};
        for (int ax : active) act_flag[ax] = true;

        for (int i = 0; i < 7; ++i) {
            for (int j = i; j < 7; ++j) {
                double rem = 0.0;
                for (int p = 0; p < 6; ++p) {
                    int a0 = P[p][0], a1 = P[p][1];
                    if (act_flag[a0] && act_flag[a1]) {
                        double fac = (a0 == a1) ? 0.5 : 1.0;
                        double term = up(up(fac * Jb[i][j].h[p].abs_max()) * up(r[a0] * r[a1]));
                        rem = up(rem + term);
                    }
                }
                E[i][j] = E[j][i] = rem;
                Iv v(dn(Jc[i][j].f.lo - rem), up(Jc[i][j].f.hi + rem));
                Mc_E[i][j] = Mc_E[j][i] = v;
            }
        }
        if (!is_pd<7>(Mc_E)) return false;

        int n_act = (int)active.size();
        for (int mask = 0; mask < (1 << n_act); ++mask) {
            Iv A[7][7];
            for (int i = 0; i < 7; ++i) {
                for (int j = i; j < 7; ++j) {
                    double alo = Jc[i][j].f.lo, ahi = Jc[i][j].f.hi;
                    for (int bit = 0; bit < n_act; ++bit) {
                        int k = active[bit];
                        double rk = r[k];
                        if (mask & (1 << bit)) {
                            alo = dn(alo + dn(Jc[i][j].g[k].lo * rk));
                            ahi = up(ahi + up(Jc[i][j].g[k].hi * rk));
                        } else {
                            alo = dn(alo + dn(-Jc[i][j].g[k].hi * rk));
                            ahi = up(ahi + up(-Jc[i][j].g[k].lo * rk));
                        }
                    }
                    Iv v(dn(alo - E[i][j]), up(ahi + E[i][j]));
                    A[i][j] = A[j][i] = v;
                }
            }
            if (!is_pd<7>(A)) return false;
        }
        return true;
    }

    template <typename EvalFn>
    bool verify_box_stack(const std::vector<std::array<double, 6>>& init_boxes,
                          const std::vector<int>& active, EvalFn&& eval_fn,
                          int max_depth, uint64_t& box_count,
                          std::atomic<bool>& global_ok,
                          std::array<double, 6>& fail_box,
                          int& fail_depth) const {
        struct Node { std::array<double, 6> b; int depth; };
        std::vector<Node> stk;
        stk.reserve(256);
        for (const auto& bx : init_boxes) stk.push_back({bx, 0});

        while (!stk.empty()) {
            if (!global_ok.load(std::memory_order_relaxed)) return false;
            Node cur = stk.back();
            stk.pop_back();
            ++box_count;
            if (check_box_taylor1(cur.b.data(), active, eval_fn)) continue;
            if (cur.depth >= max_depth) {
                fail_box = cur.b;
                fail_depth = cur.depth;
                return false;
            }
            int best_ax = active[0];
            double best_w = -1.0;
            for (int ax : active) {
                double w = cur.b[2 * ax + 1] - cur.b[2 * ax];
                if (w > best_w) { best_w = w; best_ax = ax; }
            }
            double mid = 0.5 * (cur.b[2 * best_ax] + cur.b[2 * best_ax + 1]);
            auto b1 = cur.b, b2 = cur.b;
            b1[2 * best_ax + 1] = mid;
            b2[2 * best_ax] = mid;
            stk.push_back({b1, cur.depth + 1});
            stk.push_back({b2, cur.depth + 1});
        }
        return true;
    }

    bool verify_all(const std::string& name, bool stop_on_first_fail = false) const {
        auto t_all = std::chrono::steady_clock::now();
        printf("========================================================================\n");
        printf("PART 3A RIGOROUS VERIFICATION (C++/OpenMP): %s\n", name.c_str());
        printf("========================================================================\n");
        fflush(stdout);

        double e_lo_dom = -lam.hi;
        double h_max_dom = no_overhang ? (101.0 / 64.0) : 4.0;
        double eps0 = std::ldexp(1.0, -16);
        bool all_ok = true;

        auto report_fail = [](const char* region, int it, int ih, int ie, const std::array<double, 6>& fb, int depth) {
            printf("    FIRST UNCERTIFIED BOX [%s] cell=(%d,%d,%d) depth=%d:\n", region, it, ih, ie, depth);
            printf("      var0 in [%.12g, %.12g], theta in [%.12g, %.12g], e in [%.12g, %.12g]\n",
                   fb[0], fb[1], fb[2], fb[3], fb[4], fb[5]);
            fflush(stdout);
        };

        // --- Region 2: Origin cube ---
        auto t0 = std::chrono::steady_clock::now();
        bool ok2 = verify_region2(eps0);
        double dt2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("  [Region 2: Origin cube |x| <= %.6g] %s (%.3fs)\n", eps0, ok2 ? "PASS" : "FAIL", dt2);
        fflush(stdout);
        all_ok &= ok2;
        if (stop_on_first_fail && !all_ok) {
            double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all).count();
            printf("==> STOPPED ON FIRST FAILURE (%s): FAILED in %.3fs\n\n", name.c_str(), dt_all);
            fflush(stdout);
            return false;
        }

        // --- Region 3: tau <= -3 ---
        t0 = std::chrono::steady_clock::now();
        double em3_hi = iv_exp(Iv(-3.0)).hi;
        double em6_hi = up(em3_hi * em3_hi);
        double tri3[3][2] = {{0.0, 0.0}, {em6_hi, em3_hi}, {0.0, up(0.5 * em3_hi)}};
        struct Task3 { int ih, ie, tv; double ha, hb, ea, eb; };
        std::vector<Task3> tasks3;
        for (int ih = 0; ih < nh_c; ++ih) {
            if (kh[ih + 1] <= 0.0 || kh[ih] >= h_max_dom) continue;
            double ha = std::max(kh[ih], 0.0), hb = std::min(kh[ih + 1], h_max_dom);
            for (int ie = 0; ie < ne_c; ++ie) {
                if (ke[ie + 1] <= e_lo_dom) continue;
                double ea = std::max(ke[ie], e_lo_dom), eb = ke[ie + 1];
                for (int tv = 0; tv < 3; ++tv) tasks3.push_back({ih, ie, tv, ha, hb, ea, eb});
            }
        }
        std::atomic<bool> ok3{true};
        std::atomic<uint64_t> boxes3{0};
        #pragma omp parallel for schedule(dynamic)
        for (int idx = 0; idx < (int)tasks3.size(); ++idx) {
            if (!ok3.load(std::memory_order_relaxed)) continue;
            const auto& tk = tasks3[idx];
            uint64_t bc = 0;
            std::array<double, 6> fb{}; int fd = 0;
            std::vector<std::array<double, 6>> init = {{-3.0, -3.0, tk.ha, tk.hb, tk.ea, tk.eb}};
            auto ev = [&](const Iv& tau, const Iv& theta, const Iv& e, Jet3 M[7][7]) {
                eval_M_jet(0, tk.ih, tk.ie, tau, theta, e, true, false,
                           true, tri3[tk.tv][0], tri3[tk.tv][1], false, Iv(0), false, 0, 0.0, M);
            };
            if (!verify_box_stack(init, {1, 2}, ev, 24, bc, ok3, fb, fd)) {
                bool expected = true;
                if (ok3.compare_exchange_strong(expected, false)) {
                    #pragma omp critical
                    report_fail("Region 3", 0, tk.ih, tk.ie, fb, fd);
                }
            }
            boxes3.fetch_add(bc);
        }
        double dt3 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("  [Region 3: tau <= -3] %s (%llu boxes, %.3fs)\n", ok3.load() ? "PASS" : "FAIL", (unsigned long long)boxes3.load(), dt3);
        fflush(stdout);
        all_ok &= ok3.load();
        if (stop_on_first_fail && !all_ok) {
            double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all).count();
            printf("==> STOPPED ON FIRST FAILURE (%s): FAILED in %.3fs\n\n", name.c_str(), dt_all);
            fflush(stdout);
            return false;
        }

        // --- Region 4: tau >= 51/32 ---
        t0 = std::chrono::steady_clock::now();
        double tau_max = kt.back();
        double s_max = iv_exp(Iv(-tau_max)).hi;
        struct Task4 { int ih, ie; double ha, hb, ea, eb; };
        std::vector<Task4> tasks4;
        for (int ih = 0; ih < nh_c; ++ih) {
            if (kh[ih + 1] <= 0.0 || kh[ih] >= h_max_dom) continue;
            double ha = std::max(kh[ih], 0.0), hb = std::min(kh[ih + 1], h_max_dom);
            for (int ie = 0; ie < ne_c; ++ie) {
                if (ke[ie + 1] <= e_lo_dom) continue;
                tasks4.push_back({ih, ie, ha, hb, std::max(ke[ie], e_lo_dom), ke[ie + 1]});
            }
        }
        std::atomic<bool> ok4{true};
        std::atomic<uint64_t> boxes4{0};
        #pragma omp parallel for schedule(dynamic)
        for (int idx = 0; idx < (int)tasks4.size(); ++idx) {
            if (!ok4.load(std::memory_order_relaxed)) continue;
            const auto& tk = tasks4[idx];
            uint64_t bc = 0;
            std::array<double, 6> fb{}; int fd = 0;
            std::vector<std::array<double, 6>> init = {{0.0, s_max, tk.ha, tk.hb, tk.ea, tk.eb}};
            auto ev = [&](const Iv& s_iv, const Iv& theta, const Iv& e, Jet3 M[7][7]) {
                eval_M_jet(nt_c - 1, tk.ih, tk.ie, Iv(tau_max), theta, e, true, false,
                           false, 0, 0, true, s_iv, false, 0, 0.0, M);
            };
            if (!verify_box_stack(init, {0, 1, 2}, ev, 24, bc, ok4, fb, fd)) {
                bool expected = true;
                if (ok4.compare_exchange_strong(expected, false)) {
                    #pragma omp critical
                    report_fail("Region 4 (var0=1/t)", nt_c - 1, tk.ih, tk.ie, fb, fd);
                }
            }
            boxes4.fetch_add(bc);
        }
        double dt4 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("  [Region 4: tau >= 51/32] %s (%llu boxes, %.3fs)\n", ok4.load() ? "PASS" : "FAIL", (unsigned long long)boxes4.load(), dt4);
        fflush(stdout);
        all_ok &= ok4.load();
        if (stop_on_first_fail && !all_ok) {
            double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all).count();
            printf("==> STOPPED ON FIRST FAILURE (%s): FAILED in %.3fs\n\n", name.c_str(), dt_all);
            fflush(stdout);
            return false;
        }

        if (!no_overhang) {
            // --- Region 5: |theta| >= 4, box tau ---
            t0 = std::chrono::steady_clock::now();
            struct Task5 { int it, ie; double ta, tb, ea, eb, ce; };
            std::vector<Task5> tasks5;
            for (int it = 0; it < nt_c; ++it) {
                for (int ie = 0; ie < ne_c; ++ie) {
                    if (ke[ie + 1] <= e_lo_dom) continue;
                    double ea = std::max(ke[ie], e_lo_dom), eb = ke[ie + 1];
                    tasks5.push_back({it, ie, kt[it], kt[it + 1], ea, eb, -1.0});
                    tasks5.push_back({it, ie, kt[it], kt[it + 1], ea, eb, +1.0});
                }
            }
            std::atomic<bool> ok5{true};
            std::atomic<uint64_t> boxes5{0};
            #pragma omp parallel for schedule(dynamic)
            for (int idx = 0; idx < (int)tasks5.size(); ++idx) {
                if (!ok5.load(std::memory_order_relaxed)) continue;
                const auto& tk = tasks5[idx];
                uint64_t bc = 0;
                std::array<double, 6> fb{}; int fd = 0;
                std::vector<std::array<double, 6>> init = {{tk.ta, tk.tb, 4.0, 4.0, tk.ea, tk.eb}};
                auto ev = [&](const Iv& tau, const Iv& theta, const Iv& e, Jet3 M[7][7]) {
                    eval_M_jet(tk.it, nh_c - 1, tk.ie, tau, theta, e, false, true,
                               false, 0, 0, false, Iv(0), true, tk.ce, 0.0, M);
                };
                if (!verify_box_stack(init, {0, 2}, ev, 24, bc, ok5, fb, fd)) {
                    bool expected = true;
                    if (ok5.compare_exchange_strong(expected, false)) {
                        #pragma omp critical
                        report_fail("Region 5", tk.it, nh_c - 1, tk.ie, fb, fd);
                    }
                }
                boxes5.fetch_add(bc);
            }
            double dt5 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("  [Region 5: |theta| >= 4, box tau] %s (%llu boxes, %.3fs)\n", ok5.load() ? "PASS" : "FAIL", (unsigned long long)boxes5.load(), dt5);
            fflush(stdout);
            all_ok &= ok5.load();
            if (stop_on_first_fail && !all_ok) {
                double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all).count();
                printf("==> STOPPED ON FIRST FAILURE (%s): FAILED in %.3fs\n\n", name.c_str(), dt_all);
                fflush(stdout);
                return false;
            }

            // --- Region 6: Corners |theta| >= 4 ---
            t0 = std::chrono::steady_clock::now();
            std::atomic<bool> ok6{true};
            uint64_t boxes6 = 0;
            for (int ie = 0; ie < ne_c && ok6.load(); ++ie) {
                if (ke[ie + 1] <= e_lo_dom) continue;
                double ea = std::max(ke[ie], e_lo_dom), eb = ke[ie + 1];
                for (int tv = 0; tv < 3 && ok6.load(); ++tv) {
                    for (double ce : {-1.0, 1.0}) {
                        if (!ok6.load()) break;
                        std::array<double, 6> fb{}; int fd = 0;
                        std::vector<std::array<double, 6>> init = {{-3.0, -3.0, 4.0, 4.0, ea, eb}};
                        auto ev = [&](const Iv& tau, const Iv& theta, const Iv& e, Jet3 M[7][7]) {
                            eval_M_jet(0, nh_c - 1, ie, tau, theta, e, true, true,
                                       true, tri3[tv][0], tri3[tv][1], false, Iv(0), true, ce, 0.0, M);
                        };
                        if (!verify_box_stack(init, {2}, ev, 20, boxes6, ok6, fb, fd)) {
                            ok6.store(false);
                            report_fail("Region 6a", 0, nh_c - 1, ie, fb, fd);
                        }
                    }
                }
                for (double ce : {-1.0, 1.0}) {
                    if (!ok6.load()) break;
                    std::array<double, 6> fb{}; int fd = 0;
                    std::vector<std::array<double, 6>> init = {{0.0, s_max, 4.0, 4.0, ea, eb}};
                    auto ev = [&](const Iv& s_iv, const Iv& theta, const Iv& e, Jet3 M[7][7]) {
                        eval_M_jet(nt_c - 1, nh_c - 1, ie, Iv(tau_max), theta, e, true, true,
                                   false, 0, 0, true, s_iv, true, ce, 0.0, M);
                    };
                    if (!verify_box_stack(init, {0, 2}, ev, 20, boxes6, ok6, fb, fd)) {
                        ok6.store(false);
                        report_fail("Region 6b (var0=1/t)", nt_c - 1, nh_c - 1, ie, fb, fd);
                    }
                }
            }
            double dt6 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            printf("  [Region 6: Corners |theta| >= 4] %s (%llu boxes, %.3fs)\n", ok6.load() ? "PASS" : "FAIL", (unsigned long long)boxes6, dt6);
            fflush(stdout);
            all_ok &= ok6.load();
            if (stop_on_first_fail && !all_ok) {
                double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all).count();
                printf("==> STOPPED ON FIRST FAILURE (%s): FAILED in %.3fs\n\n", name.c_str(), dt_all);
                fflush(stdout);
                return false;
            }
        }

        // --- Region 1: Box minus origin cube ---
        t0 = std::chrono::steady_clock::now();
        struct Task1 { int it, ih, ie; std::array<double, 6> box; };
        std::vector<Task1> tasks1;
        auto dyadic_cuts = [](double a, double b, double eps) {
            std::vector<double> pts = {a, b};
            if (a >= 0.0) {
                for (double v = eps; v < b; v *= 2.0) if (v > a) pts.push_back(v);
            } else {
                for (double v = -eps; v > a; v *= 2.0) if (v < b) pts.push_back(v);
            }
            std::sort(pts.begin(), pts.end());
            pts.erase(std::unique(pts.begin(), pts.end()), pts.end());
            return pts;
        };
        for (int it = 0; it < nt_c; ++it) {
            double ta = kt[it], tb = kt[it + 1];
            for (int ih = 0; ih < nh_c; ++ih) {
                if (kh[ih + 1] <= 0.0 || kh[ih] >= h_max_dom) continue;
                double ha = std::max(kh[ih], 0.0), hb = std::min(kh[ih + 1], h_max_dom);
                for (int ie = 0; ie < ne_c; ++ie) {
                    if (ke[ie + 1] <= e_lo_dom) continue;
                    double ea = std::max(ke[ie], e_lo_dom), eb = ke[ie + 1];
                    bool touches = (ta < eps0 && tb > -eps0) && (ha < eps0 && hb > 0.0) && (ea < eps0 && eb > -eps0);
                    if (!touches) {
                        tasks1.push_back({it, ih, ie, {ta, tb, ha, hb, ea, eb}});
                    } else {
                        auto tc = dyadic_cuts(ta, tb, eps0);
                        auto hc = dyadic_cuts(ha, hb, eps0);
                        auto ec = dyadic_cuts(ea, eb, eps0);
                        for (size_t i = 0; i + 1 < tc.size(); ++i)
                            for (size_t j = 0; j + 1 < hc.size(); ++j)
                                for (size_t k = 0; k + 1 < ec.size(); ++k) {
                                    if (tc[i] >= -eps0 && tc[i + 1] <= eps0 &&
                                        hc[j] >= 0.0   && hc[j + 1] <= eps0 &&
                                        ec[k] >= -eps0 && ec[k + 1] <= eps0) continue;
                                    tasks1.push_back({it, ih, ie, {tc[i], tc[i + 1], hc[j], hc[j + 1], ec[k], ec[k + 1]}});
                                }
                    }
                }
            }
        }
        std::atomic<bool> ok1{true};
        std::atomic<uint64_t> boxes1{0};
        #pragma omp parallel for schedule(dynamic)
        for (int idx = 0; idx < (int)tasks1.size(); ++idx) {
            if (!ok1.load(std::memory_order_relaxed)) continue;
            const auto& tk = tasks1[idx];
            uint64_t bc = 0;
            std::array<double, 6> fb{}; int fd = 0;
            std::vector<std::array<double, 6>> init = {tk.box};
            auto ev = [&](const Iv& tau, const Iv& theta, const Iv& e, Jet3 M[7][7]) {
                double sc = std::min(1.0, std::max({std::abs(tau.mid()), std::abs(theta.mid()), std::abs(e.mid())}));
                sc = std::max(sc, eps0);
                eval_M_jet(tk.it, tk.ih, tk.ie, tau, theta, e, false, false,
                           false, 0, 0, false, Iv(0), false, 0, sc, M);
            };
            if (!verify_box_stack(init, {0, 1, 2}, ev, 30, bc, ok1, fb, fd)) {
                bool expected = true;
                if (ok1.compare_exchange_strong(expected, false)) {
                    #pragma omp critical
                    report_fail("Region 1", tk.it, tk.ih, tk.ie, fb, fd);
                }
            }
            boxes1.fetch_add(bc);
        }
        double dt1 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("  [Region 1: Box minus origin] %s (%llu boxes, %.3fs)\n", ok1.load() ? "PASS" : "FAIL", (unsigned long long)boxes1.load(), dt1);
        all_ok &= ok1.load();

        double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all).count();
        printf("==> OVERALL %s: %s in %.3fs\n\n", name.c_str(), all_ok ? "RIGOROUSLY VERIFIED" : "FAILED", dt_all);
        fflush(stdout);
        return all_ok;
    }
};

int main(int argc, char** argv) {
    int max_threads = omp_get_max_threads();
    int use_threads = std::max(1, max_threads - 2);
    omp_set_num_threads(use_threads);
    printf("OpenMP using %d threads (max %d, leaving 2 cores free)\n\n", use_threads, max_threads);

    if (argc >= 3 && std::string(argv[1]) == "--single") {
        std::string bin_path = argv[2];
        std::string label = (argc >= 4) ? argv[3] : bin_path;
        Cert c;
        c.load(bin_path);
        bool ok = c.verify_all(label, true);
        return ok ? 0 : 1;
    }

    std::string dir = (argc > 1) ? argv[1] : ".";
    Cert c76;
    c76.load(dir + "/cert_076_polys.bin");
    bool ok76 = c76.verify_all("Theorem 9 (general, lambda = 0.76)");

    Cert c69;
    c69.load(dir + "/cert_069_polys.bin");
    bool ok69 = c69.verify_all("Proposition 11 (no overhang, lambda = 0.69)");
    return (ok76 && ok69) ? 0 : 1;
}
