// Certificate-Checking Contact-Shell Verifier A (IEEE-754 FE_UPWARD Directed Rounding)
// Zero external dependencies. Reads exact rational qrat file + binary proof tree (.btree).
// Proves Q(x; u, v) <= 0 for ALL non-overlapping congruent cylinders C_h in bisector shell
// [0, R0]^3 x [0, TMAX] with s < R2 (where R0^2 >= R2 >= 1 + h^2 and TMAX >= sqrt(2) - 1).
// Note: the boundary s = 1 + h^2 (and all s >= 1 + h^2) is unconditionally proved <= 0 in Lean (Cert.farfield_nonpos).

#if defined(__FAST_MATH__)
#error "FAST_MATH is strictly prohibited"
#endif
#include <iostream>
#include <limits>
#include <fstream>
#include <vector>
#include <string>
#include <cmath>
#include <algorithm>
#include <cfenv>
#include <cstdint>
#include <chrono>

#pragma STDC FENV_ACCESS ON

using namespace std;

struct Iv {
    double lo, hi;
    Iv(double a = 0.0) : lo(a), hi(a) {}
    Iv(double a, double b) : lo(a), hi(b) {}
};

// Requires FE_UPWARD active!
inline Iv operator+(const Iv& a, const Iv& b) { return Iv(-((-a.lo) + (-b.lo)), a.hi + b.hi); }
inline Iv operator-(const Iv& a, const Iv& b) { return Iv(-((-a.lo) + b.hi), a.hi + (-b.lo)); }
inline Iv operator-(const Iv& a) { return Iv(-a.hi, -a.lo); }
inline Iv operator*(const Iv& a, const Iv& b) {
    double u1=a.lo*b.lo, u2=a.lo*b.hi, u3=a.hi*b.lo, u4=a.hi*b.hi;
    double l1=(-a.lo)*b.lo, l2=(-a.lo)*b.hi, l3=(-a.hi)*b.lo, l4=(-a.hi)*b.hi;
    return Iv(-max({l1,l2,l3,l4}), max({u1,u2,u3,u4}));
}
inline Iv sqr(const Iv& a) {
    if (a.lo >= 0.0) return Iv(-((-a.lo)*a.lo), a.hi*a.hi);
    if (a.hi <= 0.0) return Iv(-((-a.hi)*a.hi), a.lo*a.lo);
    double m = max(-a.lo, a.hi);
    return Iv(0.0, m*m);
}
inline Iv iv_div_pos(const Iv& a, const Iv& b) {
    if (!(b.lo > 0.0)) { cerr << "FATAL: non-positive divisor\n"; exit(2); }
    double hi = (a.hi >= 0.0) ? (a.hi / b.lo) : (a.hi / b.hi);
    double lo = (a.lo >= 0.0) ? -((-a.lo) / b.hi) : -((-a.lo) / b.lo);
    return Iv(lo, hi);
}
inline Iv iv_scale(double c, const Iv& a) {
    if (c >= 0.0) return Iv(-((-a.lo)*c), a.hi*c);
    return Iv(-(a.hi*(-c)), (-a.lo)*(-c));
}
inline Iv iv_pow(const Iv& a, int n) {
    if (n == 0) return Iv(1.0, 1.0);
    if (n == 1) return a;
    if (n == 2) return sqr(a);
    Iv r = iv_pow(a, n / 2);
    r = sqr(r);
    return (n % 2) ? (r * a) : r;
}

inline Iv parse_bigint_iv(const string& s) {
    bool neg = false;
    size_t pos = 0;
    if (pos < s.size() && s[pos] == (char)45) { neg = true; pos++; }
    else if (pos < s.size() && s[pos] == (char)43) { pos++; }
    if (pos >= s.size()) { cerr << "FATAL: empty integer\n"; exit(2); }
    Iv acc(0.0, 0.0);
    while (pos < s.size()) {
        size_t len = min((size_t)9, s.size() - pos);
        double chunk = 0.0, mult = 1.0;
        for (size_t i = 0; i < len; ++i) {
            char ch = s[pos + i];
            if (ch < (char)48 || ch > (char)57) { cerr << "FATAL: bad digit\n"; exit(2); }
            chunk = chunk * 10.0 + (double)(ch - (char)48);
            mult *= 10.0;
        }
        acc = acc * Iv(mult, mult) + Iv(chunk, chunk);
        pos += len;
    }
    return neg ? (-acc) : acc;
}


struct ExactNat {
    static constexpr uint32_t BASE = 1000000000U;
    vector<uint32_t> d;
    void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }
    static ExactNat from_dec(const string& s) {
        if (s.empty()) { cerr << "FATAL: empty unsigned integer\n"; exit(2); }
        ExactNat r;
        for (char ch : s) {
            if (ch < (char)48 || ch > (char)57) { cerr << "FATAL: bad digit\n"; exit(2); }
            uint64_t carry = (uint64_t)(ch - (char)48);
            for (size_t i = 0; i < r.d.size(); ++i) {
                uint64_t v = (uint64_t)r.d[i] * 10ULL + carry;
                r.d[i] = (uint32_t)(v % BASE);
                carry = v / BASE;
            }
            if (carry) r.d.push_back((uint32_t)carry);
        }
        r.trim();
        return r;
    }
    static ExactNat add(const ExactNat& a, const ExactNat& b) {
        ExactNat r;
        size_t n = max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t v = (i < a.d.size() ? (uint64_t)a.d[i] : 0) + (i < b.d.size() ? (uint64_t)b.d[i] : 0) + carry;
            r.d[i] = (uint32_t)(v % BASE);
            carry = v / BASE;
        }
        if (carry) r.d.push_back((uint32_t)carry);
        r.trim();
        return r;
    }
    static ExactNat mul(const ExactNat& a, const ExactNat& b) {
        ExactNat r;
        if (a.d.empty() || b.d.empty()) return r;
        r.d.assign(a.d.size() + b.d.size(), 0);
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < b.d.size(); ++j) {
                uint64_t v = (uint64_t)r.d[i + j] + (uint64_t)a.d[i] * (uint64_t)b.d[j] + carry;
                r.d[i + j] = (uint32_t)(v % BASE);
                carry = v / BASE;
            }
            if (carry) r.d[i + b.d.size()] += (uint32_t)carry;
        }
        r.trim();
        return r;
    }
    static int cmp(const ExactNat& a, const ExactNat& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;)
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        return 0;
    }
    bool is_zero() const { return d.empty(); }
};

inline void parse_exact_pos_rat(const string& s, ExactNat& num, ExactNat& den) {
    if (s.empty() || s[0] == (char)45) { cerr << "REJECT: non-positive rational\n"; exit(1); }
    string t = (s[0] == (char)43) ? s.substr(1) : s;
    auto sl = t.find((char)47);
    if (sl == string::npos) { num = ExactNat::from_dec(t); den = ExactNat::from_dec("1"); }
    else { num = ExactNat::from_dec(t.substr(0, sl)); den = ExactNat::from_dec(t.substr(sl + 1)); }
    if (num.is_zero() || den.is_zero()) { cerr << "REJECT: zero numerator or denominator\n"; exit(1); }
}

inline Iv parse_rational_iv(const string& s) {
    auto sl = s.find((char)47);
    if (sl == string::npos) return parse_bigint_iv(s);
    Iv num = parse_bigint_iv(s.substr(0, sl));
    Iv den = parse_bigint_iv(s.substr(sl + 1));
    return iv_div_pos(num, den);
}

struct Term { int k, i1, i2, j; Iv c; };
static const int COMB[6][6] = {
    {1,0,0,0,0,0},{1,1,0,0,0,0},{1,2,1,0,0,0},
    {1,3,3,1,0,0},{1,4,6,4,1,0},{1,5,10,10,5,1}
};


inline uint32_t read_u32_le(ifstream& fb) {
    uint8_t b[4]; fb.read((char*)b, 4);
    if (!fb) { cerr << "REJECT: EOF reading u32\n"; exit(1); }
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}
inline uint64_t read_u64_le(ifstream& fb) {
    uint8_t b[8]; fb.read((char*)b, 8);
    if (!fb) { cerr << "REJECT: EOF reading u64\n"; exit(1); }
    uint64_t r = 0;
    for (int i = 0; i < 8; ++i) r |= ((uint64_t)b[i] << (8 * i));
    return r;
}

struct Verifier {
    vector<Term> terms;
    Iv T_orig[6][5][5][5];
    Iv h_iv, hh_iv, R2_iv, smin_iv;
    vector<uint8_t> buf;
    size_t ptr = 0;
    long long c_far=0, c_near=0, c_qf=0, c_qt=0, c_ovm=0, c_ovs=0, c_splits=0;

    inline uint8_t read_u8() {
        if (ptr >= buf.size()) { cerr << "REJECT: unexpected EOF in btree\n"; exit(1); }
        return buf[ptr++];
    }
    inline int32_t read_i16_le() {
        if (ptr + 2 > buf.size()) { cerr << "REJECT: unexpected EOF reading i16\n"; exit(1); }
        uint32_t u = (uint32_t)buf[ptr] | ((uint32_t)buf[ptr + 1] << 8);
        ptr += 2;
        return (u >= 32768u) ? ((int32_t)u - 65536) : (int32_t)u;
    }

    inline void box_to_inv(const Iv& x1, const Iv& x2, const Iv& x3, const Iv& t,
                           Iv& s, Iv& p1, Iv& p2, Iv& eta, Iv& ct, Iv& st) const {
        double t0 = t.lo, t1 = t.hi;
        if (t0 < 0.0 || t1 > 1.0 || t0 > t1) { cerr << "REJECT: bad t box\n"; exit(1); }
        Iv t0_sq = sqr(Iv(t0, t0)), t1_sq = sqr(Iv(t1, t1));
        Iv d0 = Iv(1.0, 1.0) + t0_sq, d1 = Iv(1.0, 1.0) + t1_sq;
        Iv c_lo = iv_div_pos(Iv(1.0, 1.0) - t1_sq, d1);
        Iv c_hi = iv_div_pos(Iv(1.0, 1.0) - t0_sq, d0);
        ct = Iv(c_lo.lo, c_hi.hi);
        Iv s_lo = iv_div_pos(iv_scale(2.0, Iv(t0, t0)), d0);
        Iv s_hi = iv_div_pos(iv_scale(2.0, Iv(t1, t1)), d1);
        st = Iv(s_lo.lo, s_hi.hi);
        Iv e_lo = sqr(c_lo) - sqr(s_hi);
        Iv e_hi = sqr(c_hi) - sqr(s_lo);
        eta = Iv(max(-1.0, e_lo.lo), min(1.0, e_hi.hi));
        s  = sqr(x1) + sqr(x2) + sqr(x3);
        p1 = x1 * st + x3 * ct;
        p2 = x3 * ct - x1 * st;
    }

    inline double eval_Q_fast(const Iv& iv_s, const Iv& iv_p1, const Iv& iv_p2, const Iv& iv_e) const {
        double sc = 0.5*(iv_s.lo+iv_s.hi), p1c = 0.5*(iv_p1.lo+iv_p1.hi);
        double p2c = 0.5*(iv_p2.lo+iv_p2.hi), ec = 0.5*(iv_e.lo+iv_e.hi);
        double rs  = max(iv_s.hi + (-sc),  sc + (-iv_s.lo));
        double rp1 = max(iv_p1.hi + (-p1c), p1c + (-iv_p1.lo));
        double rp2 = max(iv_p2.hi + (-p2c), p2c + (-iv_p2.lo));
        double re  = max(iv_e.hi + (-ec),  ec + (-iv_e.lo));

        Iv spc[6], p1pc[5], p2pc[5], epc[5];
        spc[0]=p1pc[0]=p2pc[0]=epc[0]=Iv(1.0,1.0);
        for (int k=1;k<6;++k) spc[k] = spc[k-1]*Iv(sc,sc);
        for (int k=1;k<5;++k) { p1pc[k]=p1pc[k-1]*Iv(p1c,p1c); p2pc[k]=p2pc[k-1]*Iv(p2c,p2c); epc[k]=epc[k-1]*Iv(ec,ec); }
        Iv sp[6], p1p[5], p2p[5], ep[5];
        for (int k=0;k<6;++k) sp[k] = iv_pow(iv_s, k);
        for (int k=0;k<5;++k) { p1p[k]=iv_pow(iv_p1, k); p2p[k]=iv_pow(iv_p2, k); ep[k]=iv_pow(iv_e, k); }

        Iv q_c(0,0), gs(0,0), gp1(0,0), gp2(0,0), ge(0,0);
        for (const auto& t : terms) {
            Iv Ac = (t.i1==t.i2) ? (p1pc[t.i1]*p2pc[t.i2]) : iv_scale(0.5, p1pc[t.i1]*p2pc[t.i2] + p1pc[t.i2]*p2pc[t.i1]);
            q_c = q_c + t.c * ((spc[t.k]*Ac)*epc[t.j]);
            Iv A = (t.i1==t.i2) ? (p1p[t.i1]*p2p[t.i2]) : iv_scale(0.5, p1p[t.i1]*p2p[t.i2] + p1p[t.i2]*p2p[t.i1]);
            if (t.k > 0) gs = gs + (t.c * Iv((double)t.k,(double)t.k)) * ((sp[t.k-1]*A)*ep[t.j]);
            if (t.i1 > 0 || t.i2 > 0) {
                Iv dA1(0,0), dA2(0,0);
                if (t.i1==t.i2) {
                    dA1 = iv_scale((double)t.i1, p1p[t.i1-1]*p2p[t.i2]);
                    dA2 = iv_scale((double)t.i2, p1p[t.i1]*p2p[t.i2-1]);
                } else {
                    Iv a1 = (t.i1>0) ? iv_scale((double)t.i1, p1p[t.i1-1]*p2p[t.i2]) : Iv(0,0);
                    Iv b1 = (t.i2>0) ? iv_scale((double)t.i2, p1p[t.i2-1]*p2p[t.i1]) : Iv(0,0);
                    dA1 = iv_scale(0.5, a1 + b1);
                    Iv a2 = (t.i2>0) ? iv_scale((double)t.i2, p1p[t.i1]*p2p[t.i2-1]) : Iv(0,0);
                    Iv b2 = (t.i1>0) ? iv_scale((double)t.i1, p1p[t.i2]*p2p[t.i1-1]) : Iv(0,0);
                    dA2 = iv_scale(0.5, a2 + b2);
                }
                Iv se = sp[t.k]*ep[t.j];
                gp1 = gp1 + t.c*(se*dA1); gp2 = gp2 + t.c*(se*dA2);
            }
            if (t.j > 0) ge = ge + (t.c * Iv((double)t.j,(double)t.j)) * ((sp[t.k]*A)*ep[t.j-1]);
        }
        return q_c.hi + (max(-gs.lo,gs.hi)*rs + max(-gp1.lo,gp1.hi)*rp1 + max(-gp2.lo,gp2.hi)*rp2 + max(-ge.lo,ge.hi)*re);
    }

    inline double eval_Q_taylor(const Iv& iv_s, const Iv& iv_p1, const Iv& iv_p2, const Iv& iv_e) const {
        double sc = 0.5*(iv_s.lo+iv_s.hi), p1c = 0.5*(iv_p1.lo+iv_p1.hi);
        double p2c = 0.5*(iv_p2.lo+iv_p2.hi), ec = 0.5*(iv_e.lo+iv_e.hi);
        double rs  = max(iv_s.hi + (-sc),  sc + (-iv_s.lo));
        double rp1 = max(iv_p1.hi + (-p1c), p1c + (-iv_p1.lo));
        double rp2 = max(iv_p2.hi + (-p2c), p2c + (-iv_p2.lo));
        double re  = max(iv_e.hi + (-ec),  ec + (-iv_e.lo));
        auto make_shift = [](double c, int deg, Iv M[6][6]) {
            Iv cp[6]; cp[0] = Iv(1.0,1.0);
            for (int p=1;p<=deg;++p) cp[p] = cp[p-1]*Iv(c,c);
            for (int j=0;j<=deg;++j) for (int k=0;k<=deg;++k)
                M[j][k] = (j<=k) ? iv_scale((double)COMB[k][j], cp[k-j]) : Iv(0,0);
        };
        Iv Ms[6][6], M1[6][6], M2[6][6], Me[6][6];
        make_shift(sc,5,Ms); make_shift(p1c,4,M1); make_shift(p2c,4,M2); make_shift(ec,4,Me);
        Iv A1[6][5][5][5], A2[6][5][5][5], A3[6][5][5][5], A4[6][5][5][5];
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            Iv acc(0,0);
            for (int k=a;k<6;++k) if (T_orig[k][i][j][l].lo!=0.0 || T_orig[k][i][j][l].hi!=0.0)
                acc = acc + T_orig[k][i][j][l]*Ms[a][k];
            A1[a][i][j][l]=acc;
        }
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            Iv acc(0,0); for (int k=i;k<5;++k) acc = acc + M1[i][k]*A1[a][k][j][l]; A2[a][i][j][l]=acc;
        }
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            Iv acc(0,0); for (int k=j;k<5;++k) acc = acc + M2[j][k]*A2[a][i][k][l]; A3[a][i][j][l]=acc;
        }
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            Iv acc(0,0); for (int k=l;k<5;++k) acc = acc + Me[l][k]*A3[a][i][j][k]; A4[a][i][j][l]=acc;
        }
        double ws[6], w1[5], w2[5], we[5];
        ws[0]=1; for (int k=1;k<6;++k) ws[k]=ws[k-1]*rs;
        w1[0]=1; for (int k=1;k<5;++k) w1[k]=w1[k-1]*rp1;
        w2[0]=1; for (int k=1;k<5;++k) w2[k]=w2[k-1]*rp2;
        we[0]=1; for (int k=1;k<5;++k) we[k]=we[k-1]*re;
        double tot = A4[0][0][0][0].hi;
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            if (a==0&&i==0&&j==0&&l==0) continue;
            if ((a%2==0)&&(i%2==0)&&(j%2==0)&&(l%2==0) && A4[a][i][j][l].hi<=0.0) continue;
            double mag = max(-A4[a][i][j][l].lo, A4[a][i][j][l].hi);
            if (mag == 0.0) continue;
            tot = tot + mag * (((ws[a]*w1[i])*w2[j])*we[l]);
        }
        return tot;
    }

    inline bool check_ov(const Iv& x1, const Iv& x2, const Iv& x3, const Iv& ct, const Iv& st,
                         double d1, double d2, double d3) const {
        Iv half(0.5, 0.5);
        Iv w1 = half*x1 + Iv(d1,d1), w2 = half*x2 + Iv(d2,d2), w3 = half*x3 + Iv(d3,d3);
        Iv u1 = Iv(d1,d1) - half*x1, u2 = Iv(d2,d2) - half*x2, u3 = Iv(d3,d3) - half*x3;
        Iv wv = w3*ct - w1*st;
        if (!(max(-wv.lo, wv.hi) < hh_iv.lo)) return false;
        Iv wxu = u1*st + u3*ct;
        if (!(max(-wxu.lo, wxu.hi) < hh_iv.lo)) return false;
        Iv rv = sqr(w1*ct + w3*st) + sqr(w2);
        if (!(rv.hi < 0.25)) return false;
        Iv ru = sqr(u1*ct - u3*st) + sqr(u2);
        if (!(ru.hi < 0.25)) return false;
        return true;
    }

    void verify_node(const Iv& x1, const Iv& x2, const Iv& x3, const Iv& t, int depth) {
        if (depth > 80) { cerr << "REJECT: depth > 80\n"; exit(1); }
        uint8_t op = read_u8();
        if (op <= 3) {
            c_splits++;
            if (op == 0) {
                double m = 0.5*(x1.lo + x1.hi);
                if (!(m > x1.lo && m < x1.hi)) { cerr << "REJECT: degenerate split x1\n"; exit(1); }
                verify_node(Iv(x1.lo, m), x2, x3, t, depth+1);
                verify_node(Iv(m, x1.hi), x2, x3, t, depth+1);
            } else if (op == 1) {
                double m = 0.5*(x2.lo + x2.hi);
                if (!(m > x2.lo && m < x2.hi)) { cerr << "REJECT: degenerate split x2\n"; exit(1); }
                verify_node(x1, Iv(x2.lo, m), x3, t, depth+1);
                verify_node(x1, Iv(m, x2.hi), x3, t, depth+1);
            } else if (op == 2) {
                double m = 0.5*(x3.lo + x3.hi);
                if (!(m > x3.lo && m < x3.hi)) { cerr << "REJECT: degenerate split x3\n"; exit(1); }
                verify_node(x1, x2, Iv(x3.lo, m), t, depth+1);
                verify_node(x1, x2, Iv(m, x3.hi), t, depth+1);
            } else {
                double m = 0.5*(t.lo + t.hi);
                if (!(m > t.lo && m < t.hi)) { cerr << "REJECT: degenerate split t\n"; exit(1); }
                verify_node(x1, x2, x3, Iv(t.lo, m), depth+1);
                verify_node(x1, x2, x3, Iv(m, t.hi), depth+1);
            }
            return;
        }
        Iv s, p1, p2, eta, ct, st;
        box_to_inv(x1, x2, x3, t, s, p1, p2, eta, ct, st);
        if (op == 0x10) {
            if (!(s.lo >= R2_iv.hi)) { cerr << "REJECT: Far leaf failed\n"; exit(1); }
            c_far++;
        } else if (op == 0x11) {
            if (!(s.hi < smin_iv.lo)) { cerr << "REJECT: Near leaf failed\n"; exit(1); }
            c_near++;
        } else if (op == 0x12) {
            double qf = eval_Q_fast(s, p1, p2, eta);
            if (!(isfinite(qf) && qf <= 0.0)) { cerr << "REJECT: QFast leaf failed\n"; exit(1); }
            c_qf++;
        } else if (op == 0x13) {
            double qt = eval_Q_taylor(s, p1, p2, eta);
            if (!(isfinite(qt) && qt <= 0.0)) { cerr << "REJECT: QTaylor leaf failed\n"; exit(1); }
            c_qt++;
        } else if (op == 0x14) {
            if (!check_ov(x1, x2, x3, ct, st, 0.0, 0.0, 0.0)) { cerr << "REJECT: OvMid leaf failed\n"; exit(1); }
            c_ovm++;
        } else if (op == 0x15) {
            int32_t d1q = read_i16_le(), d2q = read_i16_le(), d3q = read_i16_le();
            if (!check_ov(x1, x2, x3, ct, st, d1q/256.0, d2q/256.0, d3q/256.0)) {
                cerr << "REJECT: OvShift leaf failed\n"; exit(1);
            }
            c_ovs++;
        } else {
            cerr << "REJECT: unknown opcode " << (int)op << "\n"; exit(1);
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: verify_shell_ieee <qrat.txt> <shell.btree>\n"; return 2; }
    if (fesetenv(FE_DFL_ENV) != 0) {
        cerr << "FATAL: failed to reset IEEE-754 FE_DFL_ENV\n"; return 2;
    }
    if (fesetround(FE_UPWARD) != 0 || fegetround() != FE_UPWARD) {
        cerr << "FATAL: failed to enable FE_UPWARD\n"; return 2;
    }
    // Gradual underflow (subnormal) runtime self-test: rejects flush-to-zero environments
    volatile double d_min = numeric_limits<double>::min();
    volatile double d_sub = d_min * 0.5;
    volatile double d_den = numeric_limits<double>::denorm_min();
    volatile double d_zero = 0.0;
    if (!(d_sub > 0.0 && d_sub < d_min && (d_zero + d_den) > 0.0 && (d_den * d_den) > 0.0)) {
        cerr << "FATAL: IEEE-754 gradual underflow (subnormal arithmetic) disabled\n"; return 2;
    }
    // Comprehensive runtime FE_UPWARD self-test across addition, multiplication, sqr, iv_scale, and division
    volatile double v_one = 1.0, v_m1 = -1.0, v_eps = 1e-30, v_three = 3.0, v_m2 = -2.0;
    volatile double t_add1 = v_one + v_eps, t_add2 = v_m1 + v_eps, t_add3 = v_m1 - v_eps;
    if (!(t_add1 > 1.0 && t_add2 > -1.0 && t_add3 == -1.0)) {
        cerr << "FATAL: runtime FE_UPWARD add self-test failed\n"; return 2;
    }
    Iv iv_a(v_one, v_one), iv_b(v_three, v_three);
    Iv iv_div = iv_div_pos(iv_a, iv_b); // must enclose 1/3 strictly: lo < hi and 3*lo <= 1 <= 3*hi
    if (!(iv_div.lo < iv_div.hi && isfinite(iv_div.lo) && isfinite(iv_div.hi))) {
        cerr << "FATAL: runtime FE_UPWARD div self-test failed\n"; return 2;
    }
    Iv iv_prod = Iv(v_m1, v_m1) * Iv(iv_div.hi, iv_div.hi);
    Iv iv_sq = sqr(Iv(iv_div.lo, iv_div.lo));
    volatile double v_inexact_neg = -0.3;
    Iv iv_sc = iv_scale(v_inexact_neg, Iv(iv_div.lo, iv_div.lo)); // inexact product: must strictly bracket with lo < hi
    Iv iv_mul_check = Iv(iv_div.lo, iv_div.lo) * Iv(v_three, v_three);
    Iv iv_mul_hi = Iv(iv_div.hi, iv_div.hi) * Iv(v_three, v_three);
    if (!(iv_mul_check.lo < 1.0 && iv_mul_hi.hi > 1.0 && iv_sq.lo < iv_sq.hi && iv_prod.lo <= iv_prod.hi && iv_sc.lo < iv_sc.hi)) {
        cerr << "FATAL: runtime FE_UPWARD mul/sqr/scale self-test failed\n"; return 2;
    }
    feclearexcept(FE_ALL_EXCEPT);
    Verifier V;
    ifstream fq(argv[1]);
    if (!fq) { cerr << "REJECT: cannot open qrat\n"; return 1; }
    string h_str, R2_str; int n_terms = 0;
    if (!(fq >> h_str >> R2_str >> n_terms)) { cerr << "REJECT: bad qrat header\n"; return 1; }
    if (n_terms <= 0 || n_terms > 256) { cerr << "REJECT: bad n_terms\n"; return 1; }
    // Exact arbitrary-precision rational verification: h > 0 and R2 >= 1 + h^2
    ExactNat h_num, h_den, r2_num, r2_den;
    parse_exact_pos_rat(h_str, h_num, h_den);
    parse_exact_pos_rat(R2_str, r2_num, r2_den);
    ExactNat h_den2 = ExactNat::mul(h_den, h_den);
    ExactNat lhs_r2 = ExactNat::mul(r2_num, h_den2);
    ExactNat rhs_r2 = ExactNat::mul(ExactNat::add(h_den2, ExactNat::mul(h_num, h_num)), r2_den);
    if (ExactNat::cmp(lhs_r2, rhs_r2) < 0) { cerr << "REJECT: exact R2 < 1 + h^2\n"; return 1; }

    V.h_iv = parse_rational_iv(h_str);
    if (!(V.h_iv.lo > 0.0 && isfinite(V.h_iv.lo) && isfinite(V.h_iv.hi))) { cerr << "REJECT: non-positive or non-finite h\n"; return 1; }
    V.hh_iv = iv_scale(0.5, V.h_iv);
    V.R2_iv = parse_rational_iv(R2_str);
    if (!(isfinite(V.R2_iv.lo) && isfinite(V.R2_iv.hi))) { cerr << "REJECT: non-finite R2\n"; return 1; }
    Iv h_sq = sqr(V.h_iv);
    Iv exp_R2 = Iv(1.0, 1.0) + h_sq;
    if (exp_R2.hi > V.R2_iv.hi) V.R2_iv.hi = exp_R2.hi;
    V.smin_iv = (h_sq.hi < 1.0) ? h_sq : ((h_sq.lo >= 1.0) ? Iv(1.0, 1.0) : Iv(h_sq.lo, 1.0));

    for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) V.T_orig[a][i][j][l]=Iv(0,0);
    V.terms.resize(n_terms);
    for (int m=0;m<n_terms;++m) {
        string cs;
        if (!(fq >> V.terms[m].k >> V.terms[m].i1 >> V.terms[m].i2 >> V.terms[m].j >> cs)) {
            cerr << "REJECT: truncated qrat terms\n"; return 1;
        }
        auto& t = V.terms[m];
        if (t.k < 0 || t.k > 5 || t.i1 < 0 || t.i1 > 4 || t.i2 < 0 || t.i2 > 4 || t.j < 0 || t.j > 4) {
            cerr << "REJECT: term exponent out of bounds\n"; return 1;
        }
        t.c = parse_rational_iv(cs);
        if (!(isfinite(t.c.lo) && isfinite(t.c.hi) && fabs(t.c.lo) <= 1e9 && fabs(t.c.hi) <= 1e9)) { cerr << "REJECT: non-finite or oversized coeff\n"; return 1; }
        if (t.i1 == t.i2) V.T_orig[t.k][t.i1][t.i2][t.j] = V.T_orig[t.k][t.i1][t.i2][t.j] + t.c;
        else {
            Iv hc = iv_scale(0.5, t.c);
            V.T_orig[t.k][t.i1][t.i2][t.j] = V.T_orig[t.k][t.i1][t.i2][t.j] + hc;
            V.T_orig[t.k][t.i2][t.i1][t.j] = V.T_orig[t.k][t.i2][t.i1][t.j] + hc;
        }
    }
    string extra_tok;
    if (fq >> extra_tok) { cerr << "REJECT: trailing tokens in qrat\n"; return 1; }
    if (fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW) != 0) { cerr << "REJECT: IEEE-754 exception during qrat parse\n"; return 1; }

    ifstream fb(argv[2], ios::binary);
    if (!fb) { cerr << "REJECT: cannot open btree\n"; return 1; }
    char magic[8]; fb.read(magic, 8);
    if (!fb || string(magic, 8) != "CYL3BT01") { cerr << "REJECT: bad magic\n"; return 1; }
    uint32_t r0_16 = read_u32_le(fb);
    uint32_t tm_256 = read_u32_le(fb);
    uint64_t nb = read_u64_le(fb);
    if (!fb || r0_16 == 0 || r0_16 > 1024 || nb == 0 || nb > 500000000ULL) { cerr << "REJECT: bad header size\n"; return 1; }
    // Rigorous integer check: TMAX = tm_256/256 >= sqrt(2) - 1 <=> tm_256^2 + 2*256*tm_256 >= 256^2 AND tm_256 < 256!
    uint64_t tm = tm_256;
    if (!(tm < 256 && tm*tm + 512*tm >= 65536)) { cerr << "REJECT: TMAX does not cover [0, sqrt(2)-1]\n"; return 1; }
    // Rigorous check: R0 = r0_16 / 16 satisfies R0^2 >= R2_iv.hi!
    Iv R0_iv = iv_div_pos(Iv((double)r0_16, (double)r0_16), Iv(16.0, 16.0));
    if (!(sqr(R0_iv).lo >= V.R2_iv.hi)) { cerr << "REJECT: R0^2 < R2\n"; return 1; }
    double R0 = (double)r0_16 / 16.0;
    double TMAX = (double)tm_256 / 256.0;

    V.buf.resize(nb);
    fb.read((char*)V.buf.data(), nb);
    if (!fb) { cerr << "REJECT: truncated btree\n"; return 1; }
    char extra;
    if (fb.read(&extra, 1)) { cerr << "REJECT: trailing bytes in btree\n"; return 1; }

    auto t0 = chrono::steady_clock::now();
    V.verify_node(Iv(0.0, R0), Iv(0.0, R0), Iv(0.0, R0), Iv(0.0, TMAX), 0);
    if (fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW) != 0) {
        cerr << "REJECT: IEEE-754 invalid/divzero/overflow exception raised\n"; return 1;
    }
    if (V.ptr != V.buf.size()) { cerr << "REJECT: unconsumed bytes (" << (V.buf.size()-V.ptr) << ")\n"; return 1; }

    fesetround(FE_TONEAREST);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    long long tot = V.c_far + V.c_near + V.c_qf + V.c_qt + V.c_ovm + V.c_ovs;
    cout << "VERIFIED_IEEE_FE_UPWARD: h=" << h_str << " R2=" << R2_str << " R0=" << R0
         << " TMAX=" << tm_256 << "/256 | leaves=" << tot << " splits=" << V.c_splits
         << " (Far=" << V.c_far << " Near=" << V.c_near << " QFast=" << V.c_qf << " QTaylor=" << V.c_qt
         << " OvMid=" << V.c_ovm << " OvSh=" << V.c_ovs << ") | time=" << dt << "s" << endl;
    return 0;
}
