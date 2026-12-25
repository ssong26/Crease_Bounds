/*
 * Part 3B (C++ / OpenMP): Rigorous interval-arithmetic verification of
 * Proposition 12 and properties (a)-(f) of crease_map.npz.
 *
 * Compile with Visual Studio 2022 Professional (x64):
 *   cl /O2 /fp:strict /EHsc /openmp part3b_rigorous_crease.cpp
 *
 * Rigorous guarantees:
 * - Compiled with /fp:strict (strict IEEE 754 binary64, no fast-math).
 * - Outward rounding via std::nextafter on every arithmetic operation.
 * - Elementary functions (exp, sin, cos, sqrt) computed with rigorous bounds
 *   (Taylor series + Lagrange remainder for exp/sin/cos; nextafter for sqrt).
 * - Iterated 1D/2D 2-point Gauss-Legendre quadrature with rigorous O(r^4)
 *   4th-derivative remainders via 1D degree-4 Taylor arithmetic (T4).
 * - Exact algebraic cancellation of sin^2 + cos^2 - 1 = 0 in J - 1 and e1, e2.
 * - Exact ODE hull for kappa^2(s) on [sa, sb]: hull(k2(sa), k2(sb), a([sa,sb])).
 * - Leaves 2 CPU cores free (omp_get_max_threads() - 2).
 */

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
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

    double abs_max() const { return std::max(std::abs(lo), std::abs(hi)); }
    Iv hull(const Iv& o) const { return Iv(std::min(lo, o.lo), std::max(hi, o.hi)); }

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
        if (o.lo <= 0.0 && o.hi >= 0.0) {
            std::cerr << "ERROR: interval division by zero!\n";
            std::exit(2);
        }
        return (*this) * Iv(dn(1.0 / o.hi), up(1.0 / o.lo));
    }
    Iv sqrt() const {
        return Iv(std::max(0.0, dn(std::sqrt(lo))), up(std::sqrt(hi)));
    }
};

inline Iv operator+(double a, const Iv& b) { return Iv(a) + b; }
inline Iv operator-(double a, const Iv& b) { return Iv(a) - b; }
inline Iv operator*(double a, const Iv& b) { return Iv(a) * b; }
inline Iv operator/(double a, const Iv& b) { return Iv(a) / b; }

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
    Iv a = exp_pt(x.lo), b = exp_pt(x.hi);
    return Iv(a.lo, b.hi);
}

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

inline Iv iv_sin(const Iv& x) { return iv_cos(x - Iv(HALF_PI_LO, HALF_PI_HI)); }

static const Iv HALF_PI(HALF_PI_LO, HALF_PI_HI);
static const Iv INV_HALF_PI = Iv(1.0) / HALF_PI;
static const Iv INV_SQRT3 = Iv(1.0) / Iv(3.0).sqrt();
static const Iv FOUR_OVER_45(dn(4.0 / 45.0), up(4.0 / 45.0));
static const Iv EIGHT_OVER_45(dn(8.0 / 45.0), up(8.0 / 45.0));

// 1D Degree-4 Taylor series: c[k] = f^(k) / k!
struct T4 {
    Iv c[5];
    T4() = default;
    T4(const Iv& c0, const Iv& c1, const Iv& c2, const Iv& c3, const Iv& c4) {
        c[0] = c0; c[1] = c1; c[2] = c2; c[3] = c3; c[4] = c4;
    }
    static T4 constant(const Iv& v) { return T4(v, Iv(0), Iv(0), Iv(0), Iv(0)); }
    static T4 from_derivs(const Iv& d0, const Iv& d1, const Iv& d2, const Iv& d3, const Iv& d4) {
        return T4(d0, d1, d2 * Iv(0.5), d3 * Iv(dn(1.0 / 6.0), up(1.0 / 6.0)), d4 * Iv(dn(1.0 / 24.0), up(1.0 / 24.0)));
    }
    T4 operator-() const { return T4(-c[0], -c[1], -c[2], -c[3], -c[4]); }
    T4 operator+(const T4& o) const { return T4(c[0]+o.c[0], c[1]+o.c[1], c[2]+o.c[2], c[3]+o.c[3], c[4]+o.c[4]); }
    T4 operator-(const T4& o) const { return T4(c[0]-o.c[0], c[1]-o.c[1], c[2]-o.c[2], c[3]-o.c[3], c[4]-o.c[4]); }
    T4 operator+(const Iv& v) const { return T4(c[0]+v, c[1], c[2], c[3], c[4]); }
    T4 operator-(const Iv& v) const { return T4(c[0]-v, c[1], c[2], c[3], c[4]); }
    T4 operator*(const Iv& v) const { return T4(c[0]*v, c[1]*v, c[2]*v, c[3]*v, c[4]*v); }
    T4 operator*(const T4& o) const {
        return T4(
            c[0]*o.c[0],
            c[0]*o.c[1] + c[1]*o.c[0],
            c[0]*o.c[2] + c[1]*o.c[1] + c[2]*o.c[0],
            c[0]*o.c[3] + c[1]*o.c[2] + c[2]*o.c[1] + c[3]*o.c[0],
            c[0]*o.c[4] + c[1]*o.c[3] + c[2]*o.c[2] + c[3]*o.c[1] + c[4]*o.c[0]
        );
    }
    T4 sqr() const {
        return T4(
            c[0].sqr(),
            2.0 * c[0] * c[1],
            2.0 * c[0] * c[2] + c[1].sqr(),
            2.0 * (c[0] * c[3] + c[1] * c[2]),
            2.0 * (c[0] * c[4] + c[1] * c[3]) + c[2].sqr()
        );
    }
    T4 operator/(const T4& o) const {
        Iv ib0 = Iv(1.0) / o.c[0];
        Iv q0 = c[0] * ib0;
        Iv q1 = (c[1] - o.c[1] * q0) * ib0;
        Iv q2 = (c[2] - o.c[1] * q1 - o.c[2] * q0) * ib0;
        Iv q3 = (c[3] - o.c[1] * q2 - o.c[2] * q1 - o.c[3] * q0) * ib0;
        Iv q4 = (c[4] - o.c[1] * q3 - o.c[2] * q2 - o.c[3] * q1 - o.c[4] * q0) * ib0;
        return T4(q0, q1, q2, q3, q4);
    }
    T4 operator/(const Iv& v) const { return (*this) * (Iv(1.0) / v); }
};

inline T4 operator*(double a, const T4& b) { return b * Iv(a); }
inline T4 operator*(const Iv& a, const T4& b) { return b * a; }

static T4 t4_exp_ax(const Iv& x, double a) {
    Iv e = iv_exp(Iv(a) * x);
    Iv a2(a * a), a3(a * a * a), a4(a * a * a * a);
    return T4(e, Iv(a) * e, a2 * Iv(0.5) * e, a3 * Iv(dn(1.0/6.0), up(1.0/6.0)) * e, a4 * Iv(dn(1.0/24.0), up(1.0/24.0)) * e);
}

static void t4_sin_cos_ay(const Iv& y, const Iv& a, T4& ts, T4& tc) {
    Iv ay = a * y;
    Iv s = iv_sin(ay), c = iv_cos(ay);
    Iv a2 = a.sqr(), a3 = a2 * a, a4 = a2.sqr();
    Iv inv6(dn(1.0/6.0), up(1.0/6.0)), inv24(dn(1.0/24.0), up(1.0/24.0));
    ts = T4(s, a * c, -Iv(0.5) * a2 * s, -(a3 * inv6) * c, (a4 * inv24) * s);
    tc = T4(c, -a * s, -Iv(0.5) * a2 * c, (a3 * inv6) * s, (a4 * inv24) * c);
}

struct CreaseData {
    int ns_c, nt_c;
    double h_val;
    Iv h;
    std::vector<double> sk, tk;
    std::vector<double> c1, c2_orig; // (74 x 22)
    std::vector<Iv> c2_iv;           // (74 x 22)
    std::vector<Iv> Ts, Ty;          // (ns_c*16), (nt_c*16)
    std::vector<std::array<Iv, 5>> ids_p, idy_p;
    // P1, P2: [is_c * nt_c + it][16]
    std::vector<std::array<Iv, 16>> P1, P2;

    void load(const std::string& path) {
        std::ifstream f(path, std::ios::binary);
        if (!f) { std::cerr << "Cannot open " << path << "\n"; std::exit(1); }
        f.read(reinterpret_cast<char*>(&ns_c), sizeof(int));
        f.read(reinterpret_cast<char*>(&nt_c), sizeof(int));
        f.read(reinterpret_cast<char*>(&h_val), sizeof(double));
        h = Iv(h_val);
        sk.resize(ns_c + 1); tk.resize(nt_c + 1);
        f.read(reinterpret_cast<char*>(sk.data()), sk.size() * sizeof(double));
        f.read(reinterpret_cast<char*>(tk.data()), tk.size() * sizeof(double));
        int ns_b = 2 * (ns_c + 1), nt_b = 2 * (nt_c + 1);
        c1.resize(ns_b * nt_b); c2_orig.resize(ns_b * nt_b);
        f.read(reinterpret_cast<char*>(c1.data()), c1.size() * sizeof(double));
        f.read(reinterpret_cast<char*>(c2_orig.data()), c2_orig.size() * sizeof(double));

        auto read_mat = [&](std::vector<Iv>& dst, int n) {
            std::vector<double> lo(n * 16), hi(n * 16);
            f.read(reinterpret_cast<char*>(lo.data()), lo.size() * sizeof(double));
            f.read(reinterpret_cast<char*>(hi.data()), hi.size() * sizeof(double));
            dst.resize(n * 16);
            for (int i = 0; i < n * 16; ++i) dst[i] = Iv(lo[i], hi[i]);
        };
        read_mat(Ts, ns_c);
        read_mat(Ty, nt_c);

        auto read_p = [&](std::vector<std::array<Iv, 5>>& dst, int n) {
            dst.resize(n);
            for (int i = 0; i < n; ++i)
                for (int p = 0; p < 5; ++p) {
                    double ab[2]; f.read(reinterpret_cast<char*>(ab), sizeof(ab));
                    dst[i][p] = Iv(ab[0], ab[1]);
                }
        };
        read_p(ids_p, ns_c);
        read_p(idy_p, nt_c);

        P1.resize(ns_c * nt_c);
        P2.resize(ns_c * nt_c);
        for (int is_c = 0; is_c < ns_c; ++is_c) {
            for (int it = 0; it < nt_c; ++it) {
                Iv blk[4][4];
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        blk[i][j] = Iv(c1[(2 * is_c + i) * nt_b + (2 * it + j)]);
                matmul_2d(blk, &Ts[is_c * 16], &Ty[it * 16], P1[is_c * nt_c + it].data());
            }
        }
        set_k(Iv(c2_orig[36 * nt_b + 21]));
    }

    static void matmul_2d(const Iv C[4][4], const Iv* Ts, const Iv* Ty, Iv out[16]) {
        Iv R1[4][4];
        for (int i = 0; i < 4; ++i)
            for (int a1 = 0; a1 < 4; ++a1) {
                Iv acc(0.0);
                for (int j = 0; j < 4; ++j) acc = acc + C[i][j] * Ty[a1 * 4 + j];
                R1[i][a1] = acc;
            }
        for (int a0 = 0; a0 < 4; ++a0)
            for (int a1 = 0; a1 < 4; ++a1) {
                Iv acc(0.0);
                for (int i = 0; i < 4; ++i) acc = acc + R1[i][a1] * Ts[a0 * 4 + i];
                out[a0 * 4 + a1] = acc;
            }
    }

    void set_k(const Iv& k_iv) {
        int ns_b = 2 * (ns_c + 1), nt_b = 2 * (nt_c + 1);
        c2_iv.resize(ns_b * nt_b);
        for (int i = 0; i < ns_b * nt_b; ++i) c2_iv[i] = Iv(c2_orig[i]);
        c2_iv[36 * nt_b + 21] = k_iv;
        Iv ds0 = (Iv(sk[1]) - Iv(sk[0])) / Iv(3.0);
        for (int j = 0; j < nt_b; ++j) {
            c2_iv[1 * nt_b + j] = c2_iv[0 * nt_b + j] + (c2_iv[0 * nt_b + j] + h) * ds0;
        }
        for (int is_c = 0; is_c < ns_c; ++is_c) {
            for (int it = 0; it < nt_c; ++it) {
                Iv blk[4][4];
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j)
                        blk[i][j] = c2_iv[(2 * is_c + i) * nt_b + (2 * it + j)];
                matmul_2d(blk, &Ts[is_c * 16], &Ty[it * 16], P2[is_c * nt_c + it].data());
            }
        }
    }

    inline Iv eval_p_deriv(const Iv P[16], const Iv u_p[4], const Iv v_p[4], int da, int db, const Iv& sc) const {
        static constexpr double FACT[4] = {1.0, 1.0, 2.0, 6.0};
        Iv acc(0.0);
        for (int a = da; a < 4; ++a) {
            double fa = FACT[a] / FACT[a - da];
            Iv in(0.0);
            for (int b = db; b < 4; ++b) {
                double fb = FACT[b] / FACT[b - db];
                in = in + (fb * P[a * 4 + b]) * v_p[b - db];
            }
            acc = acc + (fa * u_p[a - da]) * in;
        }
        return acc * sc;
    }

    inline void local_uv(int is_c, int it, const Iv& s, const Iv& y, Iv u_p[4], Iv v_p[4]) const {
        Iv ur = (s - Iv(sk[is_c])) * ids_p[is_c][1];
        Iv vr = (y - Iv(tk[it])) * idy_p[it][1];
        Iv u(std::max(0.0, ur.lo), std::min(1.0, ur.hi));
        Iv v(std::max(0.0, vr.lo), std::min(1.0, vr.hi));
        u_p[0] = Iv(1.0); u_p[1] = u; u_p[2] = u.sqr(); u_p[3] = u_p[2] * u;
        v_p[0] = Iv(1.0); v_p[1] = v; v_p[2] = v.sqr(); v_p[3] = v_p[2] * v;
    }

    struct ValOut { Iv f1, g1, f2, g2, Jm1, J, Js, sT, cT; };

    ValOut eval_vals(int is_c, int it, const Iv& s, const Iv& y) const {
        Iv u_p[4], v_p[4];
        local_uv(is_c, it, s, y, u_p, v_p);
        const Iv* P1c = P1[is_c * nt_c + it].data();
        const Iv* P2c = P2[is_c * nt_c + it].data();
        auto d1 = [&](int a, int b) { return eval_p_deriv(P1c, u_p, v_p, a, b, ids_p[is_c][a] * idy_p[it][b]); };
        auto d2 = [&](int a, int b) { return eval_p_deriv(P2c, u_p, v_p, a, b, ids_p[is_c][a] * idy_p[it][b]); };

        Iv Th = HALF_PI * y;
        Iv sT = iv_sin(Th), cT = iv_cos(Th), ems = iv_exp(-s);
        Iv U = d1(0,0), Us = d1(1,0), Uss = d1(2,0), Uy = d1(0,1), Usy = d1(1,1);
        Iv Ws = d2(1,0), Wss = d2(2,0), Wy = d2(0,1), Wsy = d2(1,1);

        Iv d1v = U + Us, d2v = Uy * INV_HALF_PI;
        Iv f1 = sT + d1v, g1 = cT + d2v;
        Iv f2 = ems * Ws - cT, g2 = sT + ems * Wy * INV_HALF_PI;
        Iv Jm1 = d1v * sT + d2v * cT + ems * (f1 * Wy * INV_HALF_PI - g1 * Ws);
        Iv J = Iv(1.0) + Jm1;
        Iv f1s = Us + Uss, g1s = Usy * INV_HALF_PI;
        Iv f2s = ems * (Wss - Ws), g2s = ems * (Wsy - Wy) * INV_HALF_PI;
        Iv Js = f1s * g2 + f1 * g2s - g1s * f2 - g1 * f2s;
        return {f1, g1, f2, g2, Jm1, J, Js, sT, cT};
    }

    struct T4Out { T4 f1, g1, f2, g2, Jm1, J, Js, sT, cT; };

    T4Out eval_t4_s(int is_c, int it, const Iv& s, const Iv& y) const {
        Iv u_p[4], v_p[4];
        local_uv(is_c, it, s, y, u_p, v_p);
        const Iv* P1c = P1[is_c * nt_c + it].data();
        const Iv* P2c = P2[is_c * nt_c + it].data();
        auto d1 = [&](int a, int b) { return eval_p_deriv(P1c, u_p, v_p, a, b, ids_p[is_c][a] * idy_p[it][b]); };
        auto d2 = [&](int a, int b) { return eval_p_deriv(P2c, u_p, v_p, a, b, ids_p[is_c][a] * idy_p[it][b]); };

        Iv z(0.0);
        Iv Th = HALF_PI * y;
        T4 tsT = T4::constant(iv_sin(Th)), tcT = T4::constant(iv_cos(Th));
        T4 tems = t4_exp_ax(s, -1.0);

        Iv U0 = d1(0,0), U1 = d1(1,0), U2 = d1(2,0), U3 = d1(3,0);
        Iv Uy0 = d1(0,1), Uy1 = d1(1,1), Uy2 = d1(2,1), Uy3 = d1(3,1);
        Iv Ws0 = d2(1,0), Ws1 = d2(2,0), Ws2 = d2(3,0);
        Iv Wy0 = d2(0,1), Wy1 = d2(1,1), Wy2 = d2(2,1), Wy3 = d2(3,1);

        T4 td1 = T4::from_derivs(U0 + U1, U1 + U2, U2 + U3, U3, z);
        T4 td2 = T4::from_derivs(Uy0, Uy1, Uy2, Uy3, z) * INV_HALF_PI;
        T4 tf1 = tsT + td1, tg1 = tcT + td2;
        T4 tWs = T4::from_derivs(Ws0, Ws1, Ws2, z, z);
        T4 tWy = T4::from_derivs(Wy0, Wy1, Wy2, Wy3, z);
        T4 tf2 = tems * tWs - tcT;
        T4 tg2 = tsT + tems * tWy * INV_HALF_PI;
        T4 tJm1 = td1 * tsT + td2 * tcT + tems * (tf1 * tWy * INV_HALF_PI - tg1 * tWs);
        T4 tJ = tJm1 + Iv(1.0);

        Iv f1d[6] = {tf1.c[0], tf1.c[1], 2.0*tf1.c[2], 6.0*tf1.c[3], z, z};
        Iv g1d[6] = {tg1.c[0], tg1.c[1], 2.0*tg1.c[2], 6.0*tg1.c[3], z, z};
        Iv Wyd[6] = {Wy0*INV_HALF_PI, Wy1*INV_HALF_PI, Wy2*INV_HALF_PI, Wy3*INV_HALF_PI, z, z};
        Iv Wsd[6] = {Ws0, Ws1, Ws2, z, z, z};
        static constexpr double BIN[6][6] = {
            {1},{1,1},{1,2,1},{1,3,3,1},{1,4,6,4,1},{1,5,10,10,5,1}
        };
        Iv Hd[6];
        for (int k = 0; k < 6; ++k) {
            Iv acc(0.0);
            for (int j = 0; j <= k; ++j) acc = acc + BIN[k][j] * (f1d[j]*Wyd[k-j] - g1d[j]*Wsd[k-j]);
            Hd[k] = acc;
        }
        Iv J5(0.0);
        for (int k = 0; k < 6; ++k) {
            double sgn = ((5 - k) & 1) ? -1.0 : 1.0;
            J5 = J5 + (sgn * BIN[5][k]) * Hd[k];
        }
        J5 = tems.c[0] * J5;
        T4 tJs(tJ.c[1], 2.0 * tJ.c[2], 3.0 * tJ.c[3], 4.0 * tJ.c[4], J5 * Iv(dn(1.0/24.0), up(1.0/24.0)));
        return {tf1, tg1, tf2, tg2, tJm1, tJ, tJs, tsT, tcT};
    }

    T4Out eval_t4_y(int is_c, int it, const Iv& s, const Iv& y) const {
        Iv u_p[4], v_p[4];
        local_uv(is_c, it, s, y, u_p, v_p);
        const Iv* P1c = P1[is_c * nt_c + it].data();
        const Iv* P2c = P2[is_c * nt_c + it].data();
        auto d1 = [&](int a, int b) { return eval_p_deriv(P1c, u_p, v_p, a, b, ids_p[is_c][a] * idy_p[it][b]); };
        auto d2 = [&](int a, int b) { return eval_p_deriv(P2c, u_p, v_p, a, b, ids_p[is_c][a] * idy_p[it][b]); };

        Iv z(0.0);
        T4 tsT, tcT;
        t4_sin_cos_ay(y, HALF_PI, tsT, tcT);
        T4 tems = T4::constant(iv_exp(-s));

        auto p1y = [&](int a) { return T4::from_derivs(d1(a,0), d1(a,1), d1(a,2), d1(a,3), z); };
        auto p2y = [&](int a) { return T4::from_derivs(d2(a,0), d2(a,1), d2(a,2), d2(a,3), z); };

        T4 tU = p1y(0), tUs = p1y(1), tUss = p1y(2);
        T4 tUy = T4::from_derivs(d1(0,1), d1(0,2), d1(0,3), z, z);
        T4 tUsy = T4::from_derivs(d1(1,1), d1(1,2), d1(1,3), z, z);
        T4 tWs = p2y(1), tWss = p2y(2);
        T4 tWy = T4::from_derivs(d2(0,1), d2(0,2), d2(0,3), z, z);
        T4 tWsy = T4::from_derivs(d2(1,1), d2(1,2), d2(1,3), z, z);

        T4 td1 = tU + tUs, td2 = tUy * INV_HALF_PI;
        T4 tf1 = tsT + td1, tg1 = tcT + td2;
        T4 tf2 = tems * tWs - tcT;
        T4 tg2 = tsT + tems * tWy * INV_HALF_PI;
        T4 tJm1 = td1 * tsT + td2 * tcT + tems * (tf1 * tWy * INV_HALF_PI - tg1 * tWs);
        T4 tJ = tJm1 + Iv(1.0);

        T4 tf1s = tUs + tUss, tg1s = tUsy * INV_HALF_PI;
        T4 tf2s = tems * (tWss - tWs), tg2s = tems * (tWsy - tWy) * INV_HALF_PI;
        T4 tJs = tf1s * tg2 + tf1 * tg2s - tg1s * tf2 - tg1 * tf2s;
        return {tf1, tg1, tf2, tg2, tJm1, tJ, tJs, tsT, tcT};
    }

    void eval_tip_y_val(int it, const Iv& y, Iv& f1, Iv& g1, Iv& f2, Iv& g2, Iv& Jm1, Iv& J) const {
        Iv u_p[4] = {Iv(1.0), Iv(0.0), Iv(0.0), Iv(0.0)};
        Iv vr = (y - Iv(tk[it])) * idy_p[it][1];
        Iv v(std::max(0.0, vr.lo), std::min(1.0, vr.hi));
        Iv v_p[4] = {Iv(1.0), v, v.sqr(), v.sqr() * v};
        const Iv* P1c = P1[it].data();
        const Iv* P2c = P2[it].data();
        auto d1y = [&](int b) { return eval_p_deriv(P1c, u_p, v_p, 0, b, idy_p[it][b]); };
        auto d2y = [&](int b) { return eval_p_deriv(P2c, u_p, v_p, 0, b, idy_p[it][b]); };
        Iv e4 = iv_exp(Iv(4.0));
        Iv Th = HALF_PI * y;
        Iv sT = iv_sin(Th), cT = iv_cos(Th);
        Iv U = d1y(0), Uy = d1y(1), W = d2y(0), Wy = d2y(1);
        f1 = sT + U; g1 = cT + Uy * INV_HALF_PI;
        f2 = e4 * (W + h) - cT; g2 = sT + e4 * Wy * INV_HALF_PI;
        Jm1 = U * sT + (Uy * INV_HALF_PI) * cT + e4 * (f1 * Wy * INV_HALF_PI - g1 * (W + h));
        J = Iv(1.0) + Jm1;
    }

    void eval_tip_y_t4(int it, const Iv& y, T4& tf1, T4& tg1, T4& tf2, T4& tg2, T4& tJm1, T4& tJ) const {
        Iv u_p[4] = {Iv(1.0), Iv(0.0), Iv(0.0), Iv(0.0)};
        Iv vr = (y - Iv(tk[it])) * idy_p[it][1];
        Iv v(std::max(0.0, vr.lo), std::min(1.0, vr.hi));
        Iv v_p[4] = {Iv(1.0), v, v.sqr(), v.sqr() * v};
        const Iv* P1c = P1[it].data();
        const Iv* P2c = P2[it].data();
        auto d1y = [&](int b) { return eval_p_deriv(P1c, u_p, v_p, 0, b, idy_p[it][b]); };
        auto d2y = [&](int b) { return eval_p_deriv(P2c, u_p, v_p, 0, b, idy_p[it][b]); };
        Iv z(0.0), e4 = iv_exp(Iv(4.0));
        T4 tsT, tcT; t4_sin_cos_ay(y, HALF_PI, tsT, tcT);
        T4 tU = T4::from_derivs(d1y(0), d1y(1), d1y(2), d1y(3), z);
        T4 tUy = T4::from_derivs(d1y(1), d1y(2), d1y(3), z, z);
        T4 tW = T4::from_derivs(d2y(0) + h, d2y(1), d2y(2), d2y(3), z);
        T4 tWy = T4::from_derivs(d2y(1), d2y(2), d2y(3), z, z);
        tf1 = tsT + tU; tg1 = tcT + tUy * INV_HALF_PI;
        tf2 = tW * e4 - tcT; tg2 = tsT + tWy * (e4 * INV_HALF_PI);
        tJm1 = tU * tsT + (tUy * INV_HALF_PI) * tcT + (tf1 * tWy * INV_HALF_PI - tg1 * tW) * e4;
        tJ = tJm1 + Iv(1.0);
    }

    Iv area_excess(int ns_sub, int ny_sub) const {
        Iv total(0.0);
        // Tip s <= -4
        Iv tip_sum(0.0);
        for (int it = 0; it < nt_c; ++it) {
            double y0 = tk[it], y1 = tk[it + 1];
            for (int q = 0; q < ny_sub; ++q) {
                double ya = y0 + (y1 - y0) * q / ny_sub;
                double yb = y0 + (y1 - y0) * (q + 1) / ny_sub;
                double yc = 0.5 * (ya + yb);
                Iv ry(std::min(dn(yb - yc), dn(yc - ya)), std::max(up(yb - yc), up(yc - ya)));
                Iv ym = Iv(yc) - ry * INV_SQRT3, yp = Iv(yc) + ry * INV_SQRT3;
                Iv f1,g1,f2,g2,Jm,Jp,J;
                eval_tip_y_val(it, ym, f1,g1,f2,g2,Jm,J);
                eval_tip_y_val(it, yp, f1,g1,f2,g2,Jp,J);
                T4 tf1,tg1,tf2,tg2,tJm1,tJ;
                eval_tip_y_t4(it, Iv(ya, yb), tf1,tg1,tf2,tg2,tJm1,tJ);
                tip_sum = tip_sum + ry * (Jm + Jp) + EIGHT_OVER_45 * (ry.sqr().sqr() * ry) * tJm1.c[4];
            }
        }
        total = total + Iv(0.5) * iv_exp(Iv(-8.0)) * HALF_PI * tip_sum;

        // Grid -4 <= s <= 7 (parallelized over cells)
        std::vector<Iv> cell_vals(ns_c * nt_c);
        #pragma omp parallel for schedule(dynamic)
        for (int idx = 0; idx < ns_c * nt_c; ++idx) {
            int is_c = idx / nt_c, it = idx % nt_c;
            double s0 = sk[is_c], s1 = sk[is_c + 1];
            double y0 = tk[it], y1 = tk[it + 1];
            Iv acc(0.0);
            for (int ks = 0; ks < ns_sub; ++ks) {
                double sa = s0 + (s1 - s0) * ks / ns_sub;
                double sb = s0 + (s1 - s0) * (ks + 1) / ns_sub;
                double sc = 0.5 * (sa + sb);
                Iv rs(std::min(dn(sb - sc), dn(sc - sa)), std::max(up(sb - sc), up(sc - sa)));
                Iv sm = Iv(sc) - rs * INV_SQRT3, sp = Iv(sc) + rs * INV_SQRT3;
                Iv e2sm = iv_exp(2.0 * sm), e2sp = iv_exp(2.0 * sp);
                Iv sb_iv(sa, sb);
                T4 te2s = t4_exp_ax(sb_iv, 2.0);
                Iv e2sb = iv_exp(2.0 * sb_iv);
                Iv rs4 = rs.sqr().sqr();
                for (int q = 0; q < ny_sub; ++q) {
                    double ya = y0 + (y1 - y0) * q / ny_sub;
                    double yb = y0 + (y1 - y0) * (q + 1) / ny_sub;
                    double yc = 0.5 * (ya + yb);
                    Iv ry(std::min(dn(yb - yc), dn(yc - ya)), std::max(up(yb - yc), up(yc - ya)));
                    Iv ym = Iv(yc) - ry * INV_SQRT3, yp = Iv(yc) + ry * INV_SQRT3;
                    Iv yb_iv(ya, yb);
                    Iv gsum = (eval_vals(is_c, it, sm, ym).Jm1 + eval_vals(is_c, it, sm, yp).Jm1) * e2sm
                            + (eval_vals(is_c, it, sp, ym).Jm1 + eval_vals(is_c, it, sp, yp).Jm1) * e2sp;
                    Iv c4s = (eval_t4_s(is_c, it, sb_iv, yb_iv).Jm1 * te2s).c[4];
                    Iv c4y = (eval_t4_y(is_c, it, sb_iv, yb_iv).Jm1 * e2sb).c[4];
                    acc = acc + HALF_PI * rs * ry * (gsum + 4.0 * FOUR_OVER_45 * (rs4 * c4s + ry.sqr().sqr() * c4y));
                }
            }
            cell_vals[idx] = acc;
        }
        for (const auto& v : cell_vals) total = total + v;
        return total;
    }

    Iv solve_k(int ns_sub, int ny_sub, Iv& slope_out) {
        int nt_b = 2 * (nt_c + 1);
        double k0 = c2_orig[36 * nt_b + 21];
        set_k(Iv(k0));
        Iv I0 = area_excess(ns_sub, ny_sub);

        // Slope dI/dk only on cells is_c in {17, 18}, it = 9
        CreaseData copy1 = *this;
        copy1.set_k(Iv(k0 + 1.0));
        Iv slope(0.0);
        int it = 9;
        double y0 = tk[it], y1 = tk[it + 1];
        for (int is_c : {17, 18}) {
            double s0 = sk[is_c], s1 = sk[is_c + 1];
            for (int ks = 0; ks < ns_sub; ++ks) {
                double sa = s0 + (s1 - s0) * ks / ns_sub;
                double sb = s0 + (s1 - s0) * (ks + 1) / ns_sub;
                double sc = 0.5 * (sa + sb);
                Iv rs(std::min(dn(sb - sc), dn(sc - sa)), std::max(up(sb - sc), up(sc - sa)));
                Iv sm = Iv(sc) - rs * INV_SQRT3, sp = Iv(sc) + rs * INV_SQRT3;
                Iv e2sm = iv_exp(2.0 * sm), e2sp = iv_exp(2.0 * sp);
                Iv sb_iv(sa, sb);
                T4 te2s = t4_exp_ax(sb_iv, 2.0);
                Iv e2sb = iv_exp(2.0 * sb_iv);
                Iv rs4 = rs.sqr().sqr();
                for (int q = 0; q < ny_sub; ++q) {
                    double ya = y0 + (y1 - y0) * q / ny_sub;
                    double yb = y0 + (y1 - y0) * (q + 1) / ny_sub;
                    double yc = 0.5 * (ya + yb);
                    Iv ry(std::min(dn(yb - yc), dn(yc - ya)), std::max(up(yb - yc), up(yc - ya)));
                    Iv ym = Iv(yc) - ry * INV_SQRT3, yp = Iv(yc) + ry * INV_SQRT3;
                    Iv yb_iv(ya, yb);
                    auto dJ = [&](const Iv& s, const Iv& y) {
                        return copy1.eval_vals(is_c, it, s, y).Jm1 - eval_vals(is_c, it, s, y).Jm1;
                    };
                    Iv gsum = (dJ(sm, ym) + dJ(sm, yp)) * e2sm + (dJ(sp, ym) + dJ(sp, yp)) * e2sp;
                    Iv c4s = ((copy1.eval_t4_s(is_c, it, sb_iv, yb_iv).Jm1 - eval_t4_s(is_c, it, sb_iv, yb_iv).Jm1) * te2s).c[4];
                    Iv c4y = ((copy1.eval_t4_y(is_c, it, sb_iv, yb_iv).Jm1 - eval_t4_y(is_c, it, sb_iv, yb_iv).Jm1) * e2sb).c[4];
                    slope = slope + HALF_PI * rs * ry * (gsum + 4.0 * FOUR_OVER_45 * (rs4 * c4s + ry.sqr().sqr() * c4y));
                }
            }
        }
        slope_out = slope;
        Iv k_star = Iv(k0) - I0 / slope;
        set_k(k_star);
        return k_star;
    }

    void compute_A_B(int ns_sub, int ny_sub, Iv& A_out, Iv& B_out) const {
        // 1. Tip s <= -4
        Iv a_tip(0.0);
        for (int it = 0; it < nt_c; ++it) {
            double y0 = tk[it], y1 = tk[it + 1];
            for (int q = 0; q < ny_sub; ++q) {
                double ya = y0 + (y1 - y0) * q / ny_sub;
                double yb = y0 + (y1 - y0) * (q + 1) / ny_sub;
                double yc = 0.5 * (ya + yb);
                Iv ry(std::min(dn(yb - yc), dn(yc - ya)), std::max(up(yb - yc), up(yc - ya)));
                Iv ym = Iv(yc) - ry * INV_SQRT3, yp = Iv(yc) + ry * INV_SQRT3;
                Iv f1,g1,f2,g2,Jm1,Jm,Jp;
                eval_tip_y_val(it, ym, f1,g1,f2,g2,Jm1,Jm);
                eval_tip_y_val(it, yp, f1,g1,f2,g2,Jm1,Jp);
                T4 tf1,tg1,tf2,tg2,tJm1,tJ;
                eval_tip_y_t4(it, Iv(ya, yb), tf1,tg1,tf2,tg2,tJm1,tJ);
                a_tip = a_tip + ry * (Jm + Jp) + EIGHT_OVER_45 * (ry.sqr().sqr() * ry) * tJ.c[4];
            }
        }
        Iv A_tip(0.0), B_tip(0.0);
        Iv pref_tip = Iv(0.5) * iv_exp(Iv(-8.0)) * HALF_PI;
        for (int it = 0; it < nt_c; ++it) {
            double y0 = tk[it], y1 = tk[it + 1];
            for (int q = 0; q < ny_sub; ++q) {
                double ya = y0 + (y1 - y0) * q / ny_sub;
                double yb = y0 + (y1 - y0) * (q + 1) / ny_sub;
                double yc = 0.5 * (ya + yb);
                Iv ry(std::min(dn(yb - yc), dn(yc - ya)), std::max(up(yb - yc), up(yc - ya)));
                Iv ym = Iv(yc) - ry * INV_SQRT3, yp = Iv(yc) + ry * INV_SQRT3;
                Iv f1m,g1m,f2m,g2m,jm1,Jm, f1p,g1p,f2p,g2p,jp1,Jp;
                eval_tip_y_val(it, ym, f1m,g1m,f2m,g2m,jm1,Jm);
                eval_tip_y_val(it, yp, f1p,g1p,f2p,g2p,jp1,Jp);
                T4 tf1,tg1,tf2,tg2,tJm1,tJ;
                eval_tip_y_t4(it, Iv(ya, yb), tf1,tg1,tf2,tg2,tJm1,tJ);
                Iv e1m = Jm * (f1m.sqr()/a_tip + g1m.sqr()*a_tip/Jm.sqr()) - Jm;
                Iv e1p = Jp * (f1p.sqr()/a_tip + g1p.sqr()*a_tip/Jp.sqr()) - Jp;
                Iv e2m = Jm * (f2m.sqr()/a_tip + g2m.sqr()*a_tip/Jm.sqr()) - Jm;
                Iv e2p = Jp * (f2p.sqr()/a_tip + g2p.sqr()*a_tip/Jp.sqr()) - Jp;
                T4 te1 = tJ * (tf1.sqr()/a_tip + tg1.sqr()*a_tip/tJ.sqr()) - tJ;
                T4 te2 = tJ * (tf2.sqr()/a_tip + tg2.sqr()*a_tip/tJ.sqr()) - tJ;
                Iv r5 = ry.sqr().sqr() * ry;
                A_tip = A_tip + pref_tip * (ry * (e1m + e1p) + EIGHT_OVER_45 * r5 * te1.c[4]);
                B_tip = B_tip + pref_tip * (ry * (e2m + e2p) + EIGHT_OVER_45 * r5 * te2.c[4]);
            }
        }

        // 2. Build flat list of all s-subintervals so we can compute a(s), Rhat2(s) sequentially
        //    and parallelize the 2D y-integrals!
        struct SStep {
            int is_c;
            double sa, sb, sc;
            Iv rs, sm, sp;
            Iv a_gl[2], ap_gl[2];
            T4 ta_s, tap_s;
            Iv Rhat2_start, Rhat2_end, Rhat2_gl[2];
            Iv k2_gl[2];
            T4 tk2_s, te2s_box;
        };
        std::vector<SStep> steps;
        for (int is_c = 0; is_c < ns_c; ++is_c) {
            int ns_this = ns_sub;
            if (is_c == 14) ns_this = 240;
            else if (is_c == 15) ns_this = 32;
            else if (is_c >= 30) ns_this = 36;
            double s0 = sk[is_c], s1 = sk[is_c + 1];
            for (int ks = 0; ks < ns_this; ++ks) {
                double sa = s0 + (s1 - s0) * ks / ns_this;
                double sb = s0 + (s1 - s0) * (ks + 1) / ns_this;
                double sc = 0.5 * (sa + sb);
                Iv rs(std::min(dn(sb - sc), dn(sc - sa)), std::max(up(sb - sc), up(sc - sa)));
                steps.push_back({is_c, sa, sb, sc, rs, Iv(sc) - rs * INV_SQRT3, Iv(sc) + rs * INV_SQRT3});
            }
        }

        struct YSub { int it; double ya, yb, yc; Iv ry, ym, yp; };
        std::vector<YSub> ysubs;
        for (int it = 0; it < nt_c; ++it) {
            int ny_this = (it == 9) ? 96 : ny_sub;
            double y0 = tk[it], y1 = tk[it + 1];
            for (int q = 0; q < ny_this; ++q) {
                double ya = y0 + (y1 - y0) * q / ny_this;
                double yb = y0 + (y1 - y0) * (q + 1) / ny_this;
                double yc = 0.5 * (ya + yb);
                Iv ry(std::min(dn(yb - yc), dn(yc - ya)), std::max(up(yb - yc), up(yc - ya)));
                ysubs.push_back({it, ya, yb, yc, ry, Iv(yc) - ry * INV_SQRT3, Iv(yc) + ry * INV_SQRT3});
            }
        }

        // Parallel pass 1: compute a_gl, ap_gl, ta_s, tap_s, and dR_full, dR_sm, dR_sp for each SStep!
        int n_steps = (int)steps.size();
        std::vector<Iv> dR_full_v(n_steps), dR_sm_v(n_steps), dR_sp_v(n_steps);
        #pragma omp parallel for schedule(dynamic)
        for (int si = 0; si < n_steps; ++si) {
            auto& st = steps[si];
            Iv s_box(st.sa, st.sb);
            Iv s_gl[2] = {st.sm, st.sp};
            Iv ag[2] = {Iv(0), Iv(0)}, apg[2] = {Iv(0), Iv(0)};
            Iv ac[5] = {}, apc[5] = {};
            std::vector<Iv> c4_Jy_box(ysubs.size());

            for (size_t yi = 0; yi < ysubs.size(); ++yi) {
                const auto& ys = ysubs[yi];
                Iv y_box(ys.ya, ys.yb);
                Iv r5y = ys.ry.sqr().sqr() * ys.ry;
                auto tJ_y_box = eval_t4_y(st.is_c, ys.it, s_box, y_box);
                c4_Jy_box[yi] = tJ_y_box.J.c[4];
                auto tJ_s_box = eval_t4_s(st.is_c, ys.it, s_box, y_box);
                for (int k = 0; k < 5; ++k) {
                    ac[k] = ac[k] + (2.0 * ys.ry) * tJ_s_box.J.c[k];
                    apc[k] = apc[k] + (2.0 * ys.ry) * tJ_s_box.Js.c[k];
                }
                for (int j = 0; j < 2; ++j) {
                    auto vm = eval_vals(st.is_c, ys.it, s_gl[j], ys.ym);
                    auto vp = eval_vals(st.is_c, ys.it, s_gl[j], ys.yp);
                    auto ty = eval_t4_y(st.is_c, ys.it, s_gl[j], y_box);
                    ag[j] = ag[j] + ys.ry * (vm.J + vp.J) + EIGHT_OVER_45 * r5y * ty.J.c[4];
                    apg[j] = apg[j] + ys.ry * (vm.Js + vp.Js) + EIGHT_OVER_45 * r5y * ty.Js.c[4];
                }
            }
            st.a_gl[0] = ag[0]; st.a_gl[1] = ag[1];
            st.ap_gl[0] = apg[0]; st.ap_gl[1] = apg[1];
            st.ta_s = T4(ac[0], ac[1], ac[2], ac[3], ac[4]);
            st.tap_s = T4(apc[0], apc[1], apc[2], apc[3], apc[4]);
            st.te2s_box = t4_exp_ax(s_box, 2.0);
            T4 th = 2.0 * st.ta_s * st.te2s_box;
            Iv hc4 = th.c[4];

            Iv hm = 2.0 * ag[0] * iv_exp(2.0 * st.sm);
            Iv hp = 2.0 * ag[1] * iv_exp(2.0 * st.sp);
            dR_full_v[si] = st.rs * (hm + hp) + EIGHT_OVER_45 * (st.rs.sqr().sqr() * st.rs) * hc4;

            auto eval_a_pt = [&](const Iv& s_pt) -> Iv {
                Iv acc(0.0);
                for (size_t yi = 0; yi < ysubs.size(); ++yi) {
                    const auto& ys = ysubs[yi];
                    Iv r5y = ys.ry.sqr().sqr() * ys.ry;
                    Iv jm = eval_vals(st.is_c, ys.it, s_pt, ys.ym).J;
                    Iv jp = eval_vals(st.is_c, ys.it, s_pt, ys.yp).J;
                    acc = acc + ys.ry * (jm + jp) + EIGHT_OVER_45 * r5y * c4_Jy_box[yi];
                }
                return acc;
            };
            for (int j = 0; j < 2; ++j) {
                Iv s_end = s_gl[j];
                Iv c_sub = Iv(0.5) * (Iv(st.sa) + s_end);
                Iv r_sub = Iv(0.5) * (s_end - Iv(st.sa));
                Iv s1 = c_sub - r_sub * INV_SQRT3, s2 = c_sub + r_sub * INV_SQRT3;
                Iv h1 = 2.0 * eval_a_pt(s1) * iv_exp(2.0 * s1);
                Iv h2 = 2.0 * eval_a_pt(s2) * iv_exp(2.0 * s2);
                Iv dR = r_sub * (h1 + h2) + EIGHT_OVER_45 * (r_sub.sqr().sqr() * r_sub) * hc4;
                if (j == 0) dR_sm_v[si] = dR; else dR_sp_v[si] = dR;
            }
        }

        // Sequential prefix sum for Rhat2 and ODE hull for kappa^2
        Iv Rcur = a_tip * iv_exp(Iv(-8.0));
        for (int si = 0; si < n_steps; ++si) {
            auto& st = steps[si];
            st.Rhat2_start = Rcur;
            st.Rhat2_end = Rcur + dR_full_v[si];
            st.Rhat2_gl[0] = Rcur + dR_sm_v[si];
            st.Rhat2_gl[1] = Rcur + dR_sp_v[si];
            st.k2_gl[0] = st.Rhat2_gl[0] * iv_exp(-2.0 * st.sm);
            st.k2_gl[1] = st.Rhat2_gl[1] * iv_exp(-2.0 * st.sp);

            Iv k2_sa = st.Rhat2_start * iv_exp(-2.0 * Iv(st.sa));
            Iv k2_sb = st.Rhat2_end * iv_exp(-2.0 * Iv(st.sb));
            Iv k2_box = k2_sa.hull(k2_sb).hull(st.ta_s.c[0]);
            Iv c1 = 2.0 * (st.ta_s.c[0] - k2_box);
            Iv c2 = st.ta_s.c[1] - c1;
            Iv c3 = (2.0 * (st.ta_s.c[2] - c2)) / Iv(3.0);
            Iv c4 = (st.ta_s.c[3] - c3) * Iv(0.5);
            st.tk2_s = T4(k2_box, c1, c2, c3, c4);
            Rcur = st.Rhat2_end;
        }

        // Parallel pass 2: compute A and B contributions for every SStep independently!
        std::vector<Iv> A_step(n_steps), B_step(n_steps);
        #pragma omp parallel for schedule(dynamic)
        for (int si = 0; si < n_steps; ++si) {
            const auto& st = steps[si];
            Iv s_box(st.sa, st.sb);
            Iv s_gl[2] = {st.sm, st.sp};
            Iv e2s_gl[2] = {iv_exp(2.0 * st.sm), iv_exp(2.0 * st.sp)};
            Iv rs4 = st.rs.sqr().sqr();

            Iv cum_J[2] = {Iv(0), Iv(0)}, cum_Js[2] = {Iv(0), Iv(0)};
            Iv cum_iJ_s[5] = {}, cum_iJs_s[5] = {};
            Iv accA(0.0), accB(0.0);

            for (size_t yi = 0; yi < ysubs.size(); ++yi) {
                const auto& ys = ysubs[yi];
                Iv y_box(ys.ya, ys.yb);
                Iv r5y = ys.ry.sqr().sqr() * ys.ry;
                Iv ry4 = ys.ry.sqr().sqr();

                // Compute 4 GL2 energy evaluations (2 in s x 2 in y)
                Iv e1_sum(0.0), e2_sum(0.0);
                for (int j = 0; j < 2; ++j) {
                    auto ty = eval_t4_y(st.is_c, ys.it, s_gl[j], y_box);
                    Iv y_nodes[2] = {ys.ym, ys.yp};
                    for (int m = 0; m < 2; ++m) {
                        // Sub-integral from ya to y_nodes[m]
                        Iv c_q = Iv(0.5) * (Iv(ys.ya) + y_nodes[m]);
                        Iv r_q = Iv(0.5) * (y_nodes[m] - Iv(ys.ya));
                        Iv y1 = c_q - r_q * INV_SQRT3, y2 = c_q + r_q * INV_SQRT3;
                        auto v1 = eval_vals(st.is_c, ys.it, s_gl[j], y1);
                        auto v2 = eval_vals(st.is_c, ys.it, s_gl[j], y2);
                        Iv r5q = r_q.sqr().sqr() * r_q;
                        Iv iJ = (cum_J[j] + r_q * (v1.J + v2.J) + EIGHT_OVER_45 * r5q * ty.J.c[4]) * HALF_PI;
                        Iv iJs = (cum_Js[j] + r_q * (v1.Js + v2.Js) + EIGHT_OVER_45 * r5q * ty.Js.c[4]) * HALF_PI;

                        auto vg = eval_vals(st.is_c, ys.it, s_gl[j], y_nodes[m]);
                        Iv a_s = st.a_gl[j], ap_s = st.ap_gl[j], k2_s = st.k2_gl[j];
                        Iv hatTh = iJ / a_s;
                        Iv ds_hT = iJs / a_s - (ap_s / a_s) * hatTh;

                        Iv a2 = a_s.sqr(), al2 = k2_s / a2, be2 = a2 / (k2_s * vg.J.sqr());
                        Iv d1 = vg.f1 - vg.sT, d2 = vg.g1 - vg.cT;
                        Iv cr1 = vg.g1 * ds_hT / vg.J;
                        Iv br1 = (al2 - Iv(1.0)) * vg.sT.sqr() + (be2 - Iv(1.0)) * vg.cT.sqr()
                               + al2 * (2.0 * vg.sT * d1 + d1.sqr())
                               + be2 * (2.0 * vg.cT * d2 + d2.sqr())
                               + k2_s * (cr1.sqr() - 2.0 * (vg.f1 / a_s) * cr1);
                        e1_sum = e1_sum + vg.J * br1 * e2s_gl[j];

                        Iv d1_2 = vg.f2 + vg.cT, d2_2 = vg.g2 - vg.sT;
                        Iv cr2 = vg.g2 * ds_hT / vg.J;
                        Iv br2 = (al2 - Iv(1.0)) * vg.cT.sqr() + (be2 - Iv(1.0)) * vg.sT.sqr()
                               + al2 * (-2.0 * vg.cT * d1_2 + d1_2.sqr())
                               + be2 * (2.0 * vg.sT * d2_2 + d2_2.sqr())
                               + k2_s * (cr2.sqr() - 2.0 * (vg.f2 / a_s) * cr2);
                        e2_sum = e2_sum + vg.J * br2 * e2s_gl[j];
                    }
                    // Advance cum_J[j], cum_Js[j] across full y-subcell
                    auto vm = eval_vals(st.is_c, ys.it, s_gl[j], ys.ym);
                    auto vp = eval_vals(st.is_c, ys.it, s_gl[j], ys.yp);
                    cum_J[j] = cum_J[j] + ys.ry * (vm.J + vp.J) + EIGHT_OVER_45 * r5y * ty.J.c[4];
                    cum_Js[j] = cum_Js[j] + ys.ry * (vm.Js + vp.Js) + EIGHT_OVER_45 * r5y * ty.Js.c[4];
                }

                // T4 in s remainder
                auto ts = eval_t4_s(st.is_c, ys.it, s_box, y_box);
                Iv iJ_s_c[5], iJs_s_c[5];
                Iv dy_box(0.0, up(2.0 * ys.ry.hi));
                Iv full_dy = 2.0 * ys.ry;
                for (int k = 0; k < 5; ++k) {
                    iJ_s_c[k] = (cum_iJ_s[k] + dy_box * ts.J.c[k]) * HALF_PI;
                    cum_iJ_s[k] = cum_iJ_s[k] + full_dy * ts.J.c[k];
                    iJs_s_c[k] = (cum_iJs_s[k] + dy_box * ts.Js.c[k]) * HALF_PI;
                    cum_iJs_s[k] = cum_iJs_s[k] + full_dy * ts.Js.c[k];
                }
                T4 t_iJ_s(iJ_s_c[0], iJ_s_c[1], iJ_s_c[2], iJ_s_c[3], iJ_s_c[4]);
                T4 t_iJs_s(iJs_s_c[0], iJs_s_c[1], iJs_s_c[2], iJs_s_c[3], iJs_s_c[4]);
                T4 t_hT_s = t_iJ_s / st.ta_s;
                T4 t_ds_s = t_iJs_s / st.ta_s - (st.tap_s / st.ta_s) * t_hT_s;
                T4 ta2_s = st.ta_s.sqr();
                T4 tal2_s = st.tk2_s / ta2_s;
                T4 tbe2_s = ta2_s / (st.tk2_s * ts.J.sqr());
                T4 td1s = ts.f1 - ts.sT, td2s = ts.g1 - ts.cT;
                T4 tcr1s = ts.g1 * t_ds_s / ts.J;
                T4 te1s = ts.J * (
                    (tal2_s - Iv(1.0)) * ts.sT.sqr() + (tbe2_s - Iv(1.0)) * ts.cT.sqr()
                    + tal2_s * (2.0 * ts.sT * td1s + td1s.sqr())
                    + tbe2_s * (2.0 * ts.cT * td2s + td2s.sqr())
                    + st.tk2_s * (tcr1s.sqr() - 2.0 * (ts.f1 / st.ta_s) * tcr1s)
                ) * st.te2s_box;
                T4 td1s2 = ts.f2 + ts.cT, td2s2 = ts.g2 - ts.sT;
                T4 tcr2s = ts.g2 * t_ds_s / ts.J;
                T4 te2s = ts.J * (
                    (tal2_s - Iv(1.0)) * ts.cT.sqr() + (tbe2_s - Iv(1.0)) * ts.sT.sqr()
                    + tal2_s * (-2.0 * ts.cT * td1s2 + td1s2.sqr())
                    + tbe2_s * (2.0 * ts.sT * td2s2 + td2s2.sqr())
                    + st.tk2_s * (tcr2s.sqr() - 2.0 * (ts.f2 / st.ta_s) * tcr2s)
                ) * st.te2s_box;

                // T4 in y remainder
                auto ty = eval_t4_y(st.is_c, ys.it, s_box, y_box);
                T4 t_iJ_y(iJ_s_c[0], HALF_PI * ty.J.c[0], HALF_PI * ty.J.c[1] * Iv(0.5),
                          HALF_PI * ty.J.c[2] / Iv(3.0), HALF_PI * ty.J.c[3] * Iv(0.25));
                T4 t_iJs_y(iJs_s_c[0], HALF_PI * ty.Js.c[0], HALF_PI * ty.Js.c[1] * Iv(0.5),
                           HALF_PI * ty.Js.c[2] / Iv(3.0), HALF_PI * ty.Js.c[3] * Iv(0.25));
                Iv ab = st.ta_s.c[0], apb = st.tap_s.c[0], k2b = st.tk2_s.c[0], e2sb = st.te2s_box.c[0];
                T4 t_hT_y = t_iJ_y / ab;
                T4 t_ds_y = t_iJs_y / ab - (apb / ab) * t_hT_y;
                Iv a2b = ab.sqr(), al2b = k2b / a2b;
                T4 tbe2_y = T4::constant(a2b / k2b) / ty.J.sqr();
                T4 td1y = ty.f1 - ty.sT, td2y = ty.g1 - ty.cT;
                T4 tcr1y = ty.g1 * t_ds_y / ty.J;
                T4 te1y = ty.J * (
                    (al2b - Iv(1.0)) * ty.sT.sqr() + (tbe2_y - Iv(1.0)) * ty.cT.sqr()
                    + al2b * (2.0 * ty.sT * td1y + td1y.sqr())
                    + tbe2_y * (2.0 * ty.cT * td2y + td2y.sqr())
                    + k2b * (tcr1y.sqr() - 2.0 * (ty.f1 / ab) * tcr1y)
                ) * e2sb;
                T4 td1y2 = ty.f2 + ty.cT, td2y2 = ty.g2 - ty.sT;
                T4 tcr2y = ty.g2 * t_ds_y / ty.J;
                T4 te2y = ty.J * (
                    (al2b - Iv(1.0)) * ty.cT.sqr() + (tbe2_y - Iv(1.0)) * ty.sT.sqr()
                    + al2b * (-2.0 * ty.cT * td1y2 + td1y2.sqr())
                    + tbe2_y * (2.0 * ty.sT * td2y2 + td2y2.sqr())
                    + k2b * (tcr2y.sqr() - 2.0 * (ty.f2 / ab) * tcr2y)
                ) * e2sb;

                Iv fac = HALF_PI * st.rs * ys.ry;
                accA = accA + fac * (e1_sum + 4.0 * FOUR_OVER_45 * (rs4 * te1s.c[4] + ry4 * te1y.c[4]));
                accB = accB + fac * (e2_sum + 4.0 * FOUR_OVER_45 * (rs4 * te2s.c[4] + ry4 * te2y.c[4]));
            }
            A_step[si] = accA;
            B_step[si] = accB;
        }

        Iv A_tot = A_tip, B_tot = B_tip;
        std::vector<double> cell_wA(ns_c, 0.0), cell_wB(ns_c, 0.0);
        for (int si = 0; si < n_steps; ++si) {
            A_tot = A_tot + A_step[si];
            B_tot = B_tot + B_step[si];
            cell_wA[steps[si].is_c] += (A_step[si].hi - A_step[si].lo);
            cell_wB[steps[si].is_c] += (B_step[si].hi - B_step[si].lo);
        }
        printf("  Top cell widths (A, B):\n");
        for (int c = 0; c < ns_c; ++c) {
            if (cell_wA[c] > 1e-6 || cell_wB[c] > 1e-6)
                printf("    is_c=%2d [%.3f, %.3f]: wA=%.3e, wB=%.3e\n", c, sk[c], sk[c+1], cell_wA[c], cell_wB[c]);
        }
        A_out = A_tot; B_out = B_tot;
    }

    bool verify_properties() const {
        int ns_b = 2 * (ns_c + 1), nt_b = 2 * (nt_c + 1);
        int idx_s0 = -1;
        for (int i = 0; i <= ns_c; ++i) if (sk[i] == 0.0) idx_s0 = i;

        bool ok_axis = true;
        for (int i = 0; i < ns_b; ++i) if (c1[i * nt_b + 0] != 0.0) ok_axis = false;
        bool ok_a = true;
        for (int i = 0; i <= 2 * idx_s0; ++i) if (c1[i * nt_b + (nt_b - 1)] != -1.0) ok_a = false;
        bool ok_b = true;
        for (int j = 0; j < nt_b; ++j) if (c1[0 * nt_b + j] != c1[1 * nt_b + j]) ok_b = false;
        bool ok_c = true;
        for (int i = ns_b - 2; i < ns_b; ++i)
            for (int j = 0; j < nt_b; ++j)
                if (c1[i * nt_b + j] != 0.0 || c2_iv[i * nt_b + j].lo != 0.0 || c2_iv[i * nt_b + j].hi != 0.0)
                    ok_c = false;

        // (f) psi2(1, pi/2) = W(0, 1) > -h
        const Iv* P2f = P2[idx_s0 * nt_c + (nt_c - 1)].data();
        Iv psi2_end(0.0);
        for (int b = 0; b < 4; ++b) psi2_end = psi2_end + P2f[0 * 4 + b];
        bool ok_f = (psi2_end + h).lo > 0.0;

        // (d) J >= 0.988 everywhere on Q using centered form
        double min_J_lo = 1e9;
        for (int it = 0; it < nt_c; ++it) {
            double y0 = tk[it], y1 = tk[it + 1];
            for (int q = 0; q < 32; ++q) {
                double ya = y0 + (y1 - y0) * q / 32, yb = y0 + (y1 - y0) * (q + 1) / 32;
                double yc = 0.5 * (ya + yb), ry = std::max(up(yb - yc), up(yc - ya));
                Iv f1,g1,f2,g2,jm1,Jc; eval_tip_y_val(it, Iv(yc), f1,g1,f2,g2,jm1,Jc);
                T4 tf1,tg1,tf2,tg2,tjm1,tJb; eval_tip_y_t4(it, Iv(ya, yb), tf1,tg1,tf2,tg2,tjm1,tJb);
                Iv Jmv = Jc + Iv(-ry, ry) * tJb.c[1];
                min_J_lo = std::min(min_J_lo, Jmv.lo);
            }
        }
        std::vector<double> cell_min_J(ns_c * nt_c, 1e9);
        #pragma omp parallel for schedule(dynamic)
        for (int idx = 0; idx < ns_c * nt_c; ++idx) {
            int is_c = idx / nt_c, it = idx % nt_c;
            double s0 = sk[is_c], s1 = sk[is_c + 1], y0 = tk[it], y1 = tk[it + 1];
            double loc_min = 1e9;
            for (int n_grid : {16, 64, 256}) {
                loc_min = 1e9;
                for (int ks = 0; ks < n_grid; ++ks) {
                    double sa = s0 + (s1 - s0) * ks / n_grid, sb = s0 + (s1 - s0) * (ks + 1) / n_grid;
                    double sc = 0.5 * (sa + sb), rs = std::max(up(sb - sc), up(sc - sa));
                    for (int q = 0; q < n_grid; ++q) {
                        double ya = y0 + (y1 - y0) * q / n_grid, yb = y0 + (y1 - y0) * (q + 1) / n_grid;
                        double yc = 0.5 * (ya + yb), ry = std::max(up(yb - yc), up(yc - ya));
                        Iv Jc = eval_vals(is_c, it, Iv(sc), Iv(yc)).J;
                        Iv dJs = eval_t4_s(is_c, it, Iv(sa, sb), Iv(ya, yb)).J.c[1];
                        Iv dJy = eval_t4_y(is_c, it, Iv(sa, sb), Iv(ya, yb)).J.c[1];
                        Iv Jmv = Jc + Iv(-rs, rs) * dJs + Iv(-ry, ry) * dJy;
                        loc_min = std::min(loc_min, Jmv.lo);
                    }
                }
                if (loc_min >= 0.988) break;
            }
            cell_min_J[idx] = loc_min;
        }
        for (double v : cell_min_J) min_J_lo = std::min(min_J_lo, v);
        bool ok_d = (min_J_lo >= 0.988);

        // (e) d_R psi_1 > 0 on free surface s > 0
        const Iv* P1f = P1[idx_s0 * nt_c + (nt_c - 1)].data();
        Iv pa[4];
        for (int a = 0; a < 4; ++a) {
            Iv acc = (a == 0) ? Iv(1.0) : Iv(0.0);
            for (int b = 0; b < 4; ++b) acc = acc + P1f[a * 4 + b];
            pa[a] = acc;
        }
        Iv b2 = pa[0] + (2.0 * pa[1] + pa[2]) / Iv(3.0);
        Iv b3 = pa[0] + pa[1] + pa[2] + pa[3];
        bool c1_z = (c1[(2 * idx_s0) * nt_b + (nt_b - 1)] == -1.0) && (c1[(2 * idx_s0 + 1) * nt_b + (nt_b - 1)] == -1.0);
        double min_f1_beyond = 1e9;
        for (int is_c = idx_s0 + 1; is_c < ns_c; ++is_c) {
            double s0 = sk[is_c], s1 = sk[is_c + 1];
            for (int ks = 0; ks < 32; ++ks) {
                double sa = s0 + (s1 - s0) * ks / 32, sb = s0 + (s1 - s0) * (ks + 1) / 32;
                min_f1_beyond = std::min(min_f1_beyond, eval_vals(is_c, nt_c - 1, Iv(sa, sb), Iv(1.0)).f1.lo);
            }
        }
        bool ok_e = c1_z && (b2.lo > 0.0) && (b3.lo >= b2.hi) && (min_f1_beyond > 0.0);

        printf("\n[Rigorous Properties (a)-(f)]\n");
        printf("  axis: %s\n", ok_axis ? "PASS" : "FAIL");
        printf("  (a) : %s\n", ok_a ? "PASS" : "FAIL");
        printf("  (b) : %s\n", ok_b ? "PASS" : "FAIL");
        printf("  (c) : %s\n", ok_c ? "PASS" : "FAIL");
        printf("  (d) : %s (rigorous min J >= %.8f, claim >= 0.988)\n", ok_d ? "PASS" : "FAIL", min_J_lo);
        printf("  (e) : %s (b2=[%.8f,%.8f], b3=[%.8f,%.8f], beyond>=%.6f)\n",
               ok_e ? "PASS" : "FAIL", b2.lo, b2.hi, b3.lo, b3.hi, min_f1_beyond);
        printf("  (f) : %s (psi2(1,pi/2) in [%.10f, %.10f] > -h=%.10f)\n",
               ok_f ? "PASS" : "FAIL", psi2_end.lo, psi2_end.hi, -h_val);
        return ok_axis && ok_a && ok_b && ok_c && ok_d && ok_e && ok_f;
    }
};

int main(int argc, char** argv) {
    int max_t = omp_get_max_threads();
    int use_t = std::max(1, max_t - 2);
    omp_set_num_threads(use_t);
    printf("OpenMP using %d threads (max %d, leaving 2 cores free)\n", use_t, max_t);

    auto t0 = std::chrono::steady_clock::now();
    std::string dir = (argc > 1) ? argv[1] : ".";
    CreaseData cd;
    cd.load(dir + "/crease_polys.bin");

    printf("========================================================================\n");
    printf("PART 3B RIGOROUS VERIFICATION (C++/OpenMP): Proposition 12\n");
    printf("========================================================================\n");
    fflush(stdout);

    Iv slope;
    Iv k_star = cd.solve_k(24, 24, slope);
    printf("k* in [%.12f, %.12f] (width = %.3e)\n", k_star.lo, k_star.hi, k_star.hi - k_star.lo);
    printf("Area slope in [%.10f, %.10f]\n", slope.lo, slope.hi);
    fflush(stdout);

    Iv A, B;
    cd.compute_A_B(10, 10, A, B);
    Iv lam = Iv(6474.0) / Iv(10000.0);
    Iv T = lam.sqr().sqr() * A + B;

    printf("A in [%.10f, %.10f] (width = %.3e)\n", A.lo, A.hi, A.hi - A.lo);
    printf("B in [%.10f, %.10f] (width = %.3e)\n", B.lo, B.hi, B.hi - B.lo);
    printf("lam^4 A + B (at lam=0.6474) in [%+.10e, %+.10e]\n", T.lo, T.hi);
    printf("Strictly negative? %s\n", (T.hi < 0.0) ? "YES" : "NO");
    fflush(stdout);

    bool props_ok = cd.verify_properties();
    bool all_ok = (T.hi < 0.0) && props_ok;
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("\n==> OVERALL Proposition 12: %s in %.3fs\n", all_ok ? "RIGOROUSLY VERIFIED" : "FAILED", dt);
    return all_ok ? 0 : 1;
}
