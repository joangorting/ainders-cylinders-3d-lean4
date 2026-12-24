// Certificate-Checking Contact-Shell Verifier B (PURE 128-BIT INTEGER FIXED-POINT ARITHMETIC)
// ZERO float, ZERO double, ZERO <cmath>, ZERO <cfenv>, ZERO external libraries!
// Uses fixed-point scale S = 2^48 with exact mathematical integer floor/ceil outward rounding.
// Verifies s < R2 (R2 >= 1 + h^2); s >= 1 + h^2 (including s = 1 + h^2) is unconditionally proved <= 0 in Lean (Cert.farfield_nonpos).

#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <algorithm>
#include <cstdint>
#include <chrono>
#include <cstdlib>
#include <iomanip>

using namespace std;

using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr int SHIFT = 48;
static constexpr i128 S_ONE = ((i128)1) << SHIFT;
static constexpr i128 SAFE_LIM = ((i128)1) << 110;
static constexpr i128 DIV_LIM = ((i128)1) << 75;

inline i128 abs128(i128 x) { return x < 0 ? -x : x; }
inline u128 uabs128(i128 x) { return x < 0 ? (u128)(-(x + 1)) + 1 : (u128)x; }
inline void check_range(i128 x) {
    if (x > SAFE_LIM || x < -SAFE_LIM) {
        cerr << "FATAL: fixed-point range overflow guard triggered\n";
        exit(2);
    }
}

inline void umul128(u128 a, u128 b, u128& hi, u128& lo) {
    u128 a0 = (uint64_t)a, a1 = a >> 64;
    u128 b0 = (uint64_t)b, b1 = b >> 64;
    u128 p00 = a0 * b0;
    u128 p01 = a0 * b1;
    u128 p10 = a1 * b0;
    u128 p11 = a1 * b1;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    lo = ((u128)(uint64_t)mid << 64) | (uint64_t)p00;
    hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}

inline i128 mul_floor_S(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    bool neg = (a < 0) != (b < 0);
    u128 hi, lo;
    umul128(uabs128(a), uabs128(b), hi, lo);
    if (hi >= ((u128)1 << (SHIFT - 2))) {
        cerr << "FATAL: 256-bit mul_floor_S overflow\n"; exit(2);
    }
    u128 q = (hi << (128 - SHIFT)) | (lo >> SHIFT);
    u128 rem = lo & (((u128)1 << SHIFT) - 1);
    if (!neg) {
        i128 res = (i128)q; check_range(res); return res;
    } else {
        u128 mag = q + (rem ? 1 : 0);
        i128 res = -(i128)mag; check_range(res); return res;
    }
}

inline i128 mul_ceil_S(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    bool neg = (a < 0) != (b < 0);
    u128 hi, lo;
    umul128(uabs128(a), uabs128(b), hi, lo);
    if (hi >= ((u128)1 << (SHIFT - 2))) {
        cerr << "FATAL: 256-bit mul_ceil_S overflow\n"; exit(2);
    }
    u128 q = (hi << (128 - SHIFT)) | (lo >> SHIFT);
    u128 rem = lo & (((u128)1 << SHIFT) - 1);
    if (!neg) {
        u128 mag = q + (rem ? 1 : 0);
        i128 res = (i128)mag; check_range(res); return res;
    } else {
        i128 res = -(i128)q; check_range(res); return res;
    }
}

inline i128 floor_div(i128 a, i128 b) {
    if (b <= 0) { cerr << "FATAL: non-positive divisor\n"; exit(2); }
    i128 q = a / b, r = a % b;
    if (r < 0) q -= 1;
    return q;
}
inline i128 ceil_div(i128 a, i128 b) {
    if (b <= 0) { cerr << "FATAL: non-positive divisor\n"; exit(2); }
    i128 q = a / b, r = a % b;
    if (r > 0) q += 1;
    return q;
}
inline i128 floor_shr(i128 a, int sh) {
    i128 d = ((i128)1) << sh;
    return floor_div(a, d);
}
inline i128 ceil_shr(i128 a, int sh) {
    i128 d = ((i128)1) << sh;
    return ceil_div(a, d);
}

struct FIv {
    i128 lo, hi; // represents [lo / 2^48, hi / 2^48]
    FIv(i128 a = 0) : lo(a), hi(a) {}
    FIv(i128 a, i128 b) : lo(a), hi(b) {}
};

inline FIv operator+(const FIv& a, const FIv& b) {
    i128 l = a.lo + b.lo, h = a.hi + b.hi;
    check_range(l); check_range(h);
    return FIv(l, h);
}
inline FIv operator-(const FIv& a, const FIv& b) {
    i128 l = a.lo - b.hi, h = a.hi - b.lo;
    check_range(l); check_range(h);
    return FIv(l, h);
}
inline FIv operator-(const FIv& a) { return FIv(-a.hi, -a.lo); }

inline FIv operator*(const FIv& a, const FIv& b) {
    i128 l1 = mul_floor_S(a.lo, b.lo), l2 = mul_floor_S(a.lo, b.hi);
    i128 l3 = mul_floor_S(a.hi, b.lo), l4 = mul_floor_S(a.hi, b.hi);
    i128 h1 = mul_ceil_S(a.lo, b.lo),  h2 = mul_ceil_S(a.lo, b.hi);
    i128 h3 = mul_ceil_S(a.hi, b.lo),  h4 = mul_ceil_S(a.hi, b.hi);
    return FIv(min(min(l1, l2), min(l3, l4)), max(max(h1, h2), max(h3, h4)));
}

inline FIv fsqr(const FIv& a) {
    if (a.lo >= 0) return FIv(mul_floor_S(a.lo, a.lo), mul_ceil_S(a.hi, a.hi));
    if (a.hi <= 0) return FIv(mul_floor_S(a.hi, a.hi), mul_ceil_S(a.lo, a.lo));
    i128 m = max(-a.lo, a.hi);
    return FIv(0, mul_ceil_S(m, m));
}

inline FIv fdiv_pos(const FIv& a, const FIv& b) {
    if (b.lo <= 0) { cerr << "FATAL: non-positive interval divisor\n"; exit(2); }
    if (abs128(a.lo) > DIV_LIM || abs128(a.hi) > DIV_LIM) {
        cerr << "FATAL: fdiv_pos dividend overflow\n"; exit(2);
    }
    i128 lo = (a.lo >= 0) ? floor_div(a.lo * S_ONE, b.hi) : floor_div(a.lo * S_ONE, b.lo);
    i128 hi = (a.hi >= 0) ? ceil_div(a.hi * S_ONE, b.lo)  : ceil_div(a.hi * S_ONE, b.hi);
    check_range(lo); check_range(hi);
    return FIv(lo, hi);
}

inline FIv fscale_int(i128 c, const FIv& a) {
    i128 l = (c >= 0) ? (c * a.lo) : (c * a.hi);
    i128 h = (c >= 0) ? (c * a.hi) : (c * a.lo);
    check_range(l); check_range(h);
    return FIv(l, h);
}

inline FIv fhalf(const FIv& a) {
    return FIv(floor_shr(a.lo, 1), ceil_shr(a.hi, 1));
}

inline FIv fpow(const FIv& a, int n) {
    if (n == 0) return FIv(S_ONE, S_ONE);
    if (n == 1) return a;
    if (n == 2) return fsqr(a);
    FIv r = fpow(a, n / 2);
    r = fsqr(r);
    return (n % 2) ? (r * a) : r;
}

// Arbitrary-precision unsigned decimal integer for exact rational parsing "p/q" -> [floor(p*2^48/q), ceil(p*2^48/q)]!
struct BigUint {
    // base 10^9 limbs, little-endian
    static constexpr uint32_t BASE = 1000000000U;
    vector<uint32_t> d;
    void trim() { while (!d.empty() && d.back() == 0) d.pop_back(); }
    static BigUint from_dec(const string& s) {
        if (s.empty()) { cerr << "FATAL: empty integer\n"; exit(2); }
        BigUint r;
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
    void mul_u64(uint64_t m) {
        u128 carry = 0;
        for (size_t i = 0; i < d.size(); ++i) {
            u128 v = (u128)d[i] * (u128)m + carry;
            d[i] = (uint32_t)(v % BASE);
            carry = v / BASE;
        }
        while (carry) { d.push_back((uint32_t)(carry % BASE)); carry /= BASE; }
        trim();
    }
    static int cmp(const BigUint& a, const BigUint& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i-- > 0;) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }
    void sub_inplace(const BigUint& b) {
        int64_t borrow = 0;
        for (size_t i = 0; i < d.size(); ++i) {
            int64_t v = (int64_t)d[i] - (i < b.d.size() ? (int64_t)b.d[i] : 0) - borrow;
            if (v < 0) { v += BASE; borrow = 1; } else borrow = 0;
            d[i] = (uint32_t)v;
        }
        trim();
    }
    void add_inplace(const BigUint& b) {
        size_t n = max(d.size(), b.d.size());
        d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t v = (uint64_t)d[i] + (i < b.d.size() ? (uint64_t)b.d[i] : 0) + carry;
            d[i] = (uint32_t)(v % BASE);
            carry = v / BASE;
        }
        if (carry) d.push_back((uint32_t)carry);
    }
    static BigUint mul(const BigUint& a, const BigUint& b) {
        BigUint r;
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
    bool is_zero() const { return d.empty(); }
};

inline void parse_exact_pos_rat(const string& s, BigUint& num, BigUint& den) {
    if (s.empty() || s[0] == (char)45) { cerr << "REJECT: non-positive rational\n"; exit(1); }
    string t = (s[0] == (char)43) ? s.substr(1) : s;
    auto sl = t.find((char)47);
    if (sl == string::npos) { num = BigUint::from_dec(t); den = BigUint::from_dec("1"); }
    else { num = BigUint::from_dec(t.substr(0, sl)); den = BigUint::from_dec(t.substr(sl + 1)); }
    if (num.is_zero() || den.is_zero()) { cerr << "REJECT: zero numerator or denominator\n"; exit(1); }
}

// Exact bitwise binary long division for floor(num * 2^SHIFT / den) and exact remainder check!
inline FIv parse_rational_fp(const string& s) {
    bool neg = false;
    string num_s, den_s = "1";
    auto sl = s.find((char)47);
    if (sl == string::npos) num_s = s;
    else { num_s = s.substr(0, sl); den_s = s.substr(sl + 1); }
    size_t pos = 0;
    if (pos < num_s.size() && num_s[pos] == (char)45) { neg = true; pos++; }
    else if (pos < num_s.size() && num_s[pos] == (char)43) { pos++; }
    BigUint num = BigUint::from_dec(num_s.substr(pos));
    BigUint den = BigUint::from_dec(den_s);
    if (den.is_zero()) { cerr << "FATAL: zero denominator\n"; exit(2); }
    num.mul_u64((uint64_t)1ULL << SHIFT);

    // Binary long division: find quotient q < 2^105 (range guard enforced below)!
    // Find highest bit b such that den * 2^b <= num
    vector<BigUint> pow2_den;
    pow2_den.push_back(den);
    while (BigUint::cmp(pow2_den.back(), num) <= 0) {
        if (pow2_den.size() > 105) { cerr << "FATAL: rational exceeds 2^105 fixed-point range\n"; exit(2); }
        BigUint nxt = pow2_den.back();
        nxt.add_inplace(nxt);
        pow2_den.push_back(nxt);
    }
    i128 q = 0;
    for (int b = (int)pow2_den.size() - 2; b >= 0; --b) {
        if (BigUint::cmp(pow2_den[b], num) <= 0) {
            num.sub_inplace(pow2_den[b]);
            q |= (((i128)1) << b);
        }
    }
    bool exact = num.is_zero();
    if (!neg) {
        return FIv(q, exact ? q : (q + 1));
    } else {
        return FIv(exact ? (-q) : (-q - 1), -q);
    }
}

struct Term { int k, i1, i2, j; FIv c; };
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

struct VerifierInt {
    vector<Term> terms;
    FIv T_orig[6][5][5][5];
    FIv h_iv, hh_iv, R2_iv, smin_iv;
    vector<uint8_t> buf;
    size_t ptr = 0;
    long long c_far=0, c_near=0, c_qf=0, c_qt=0, c_ovm=0, c_ovs=0, c_splits=0;

    inline uint8_t read_u8() {
        if (ptr >= buf.size()) { cerr << "REJECT: unexpected EOF\n"; exit(1); }
        return buf[ptr++];
    }
    inline int32_t read_i16_le() {
        if (ptr + 2 > buf.size()) { cerr << "REJECT: unexpected EOF i16\n"; exit(1); }
        uint32_t u = (uint32_t)buf[ptr] | ((uint32_t)buf[ptr + 1] << 8);
        ptr += 2;
        return (u >= 32768u) ? ((int32_t)u - 65536) : (int32_t)u;
    }

    inline void box_to_inv(const FIv& x1, const FIv& x2, const FIv& x3, const FIv& t,
                           FIv& s, FIv& p1, FIv& p2, FIv& eta, FIv& ct, FIv& st) const {
        i128 t0 = t.lo, t1 = t.hi;
        if (t0 < 0 || t1 > S_ONE || t0 > t1) { cerr << "REJECT: bad t box\n"; exit(1); }
        FIv one(S_ONE, S_ONE);
        FIv t0_sq = fsqr(FIv(t0, t0)), t1_sq = fsqr(FIv(t1, t1));
        FIv d0 = one + t0_sq, d1 = one + t1_sq;
        FIv c_lo = fdiv_pos(one - t1_sq, d1);
        FIv c_hi = fdiv_pos(one - t0_sq, d0);
        ct = FIv(c_lo.lo, c_hi.hi);
        FIv s_lo = fdiv_pos(fscale_int(2, FIv(t0, t0)), d0);
        FIv s_hi = fdiv_pos(fscale_int(2, FIv(t1, t1)), d1);
        st = FIv(s_lo.lo, s_hi.hi);
        FIv e_lo = fsqr(c_lo) - fsqr(s_hi);
        FIv e_hi = fsqr(c_hi) - fsqr(s_lo);
        eta = FIv(max(-S_ONE, e_lo.lo), min(S_ONE, e_hi.hi));
        s  = fsqr(x1) + fsqr(x2) + fsqr(x3);
        p1 = x1 * st + x3 * ct;
        p2 = x3 * ct - x1 * st;
    }

    inline i128 eval_Q_fast(const FIv& iv_s, const FIv& iv_p1, const FIv& iv_p2, const FIv& iv_e) const {
        i128 sc  = floor_shr(iv_s.lo + iv_s.hi, 1);
        i128 p1c = floor_shr(iv_p1.lo + iv_p1.hi, 1);
        i128 p2c = floor_shr(iv_p2.lo + iv_p2.hi, 1);
        i128 ec  = floor_shr(iv_e.lo + iv_e.hi, 1);
        i128 rs  = max(iv_s.hi - sc,  sc - iv_s.lo);
        i128 rp1 = max(iv_p1.hi - p1c, p1c - iv_p1.lo);
        i128 rp2 = max(iv_p2.hi - p2c, p2c - iv_p2.lo);
        i128 re  = max(iv_e.hi - ec,  ec - iv_e.lo);

        FIv spc[6], p1pc[5], p2pc[5], epc[5];
        spc[0]=p1pc[0]=p2pc[0]=epc[0]=FIv(S_ONE, S_ONE);
        for (int k=1;k<6;++k) spc[k] = spc[k-1]*FIv(sc,sc);
        for (int k=1;k<5;++k) { p1pc[k]=p1pc[k-1]*FIv(p1c,p1c); p2pc[k]=p2pc[k-1]*FIv(p2c,p2c); epc[k]=epc[k-1]*FIv(ec,ec); }
        FIv sp[6], p1p[5], p2p[5], ep[5];
        for (int k=0;k<6;++k) sp[k] = fpow(iv_s, k);
        for (int k=0;k<5;++k) { p1p[k]=fpow(iv_p1, k); p2p[k]=fpow(iv_p2, k); ep[k]=fpow(iv_e, k); }

        FIv q_c(0,0), gs(0,0), gp1(0,0), gp2(0,0), ge(0,0);
        for (const auto& t : terms) {
            FIv Ac = (t.i1==t.i2) ? (p1pc[t.i1]*p2pc[t.i2]) : fhalf(p1pc[t.i1]*p2pc[t.i2] + p1pc[t.i2]*p2pc[t.i1]);
            q_c = q_c + t.c * ((spc[t.k]*Ac)*epc[t.j]);
            FIv A = (t.i1==t.i2) ? (p1p[t.i1]*p2p[t.i2]) : fhalf(p1p[t.i1]*p2p[t.i2] + p1p[t.i2]*p2p[t.i1]);
            if (t.k > 0) gs = gs + fscale_int(t.k, t.c * ((sp[t.k-1]*A)*ep[t.j]));
            if (t.i1 > 0 || t.i2 > 0) {
                FIv dA1(0,0), dA2(0,0);
                if (t.i1==t.i2) {
                    dA1 = fscale_int(t.i1, p1p[t.i1-1]*p2p[t.i2]);
                    dA2 = fscale_int(t.i2, p1p[t.i1]*p2p[t.i2-1]);
                } else {
                    FIv a1 = (t.i1>0) ? fscale_int(t.i1, p1p[t.i1-1]*p2p[t.i2]) : FIv(0,0);
                    FIv b1 = (t.i2>0) ? fscale_int(t.i2, p1p[t.i2-1]*p2p[t.i1]) : FIv(0,0);
                    dA1 = fhalf(a1 + b1);
                    FIv a2 = (t.i2>0) ? fscale_int(t.i2, p1p[t.i1]*p2p[t.i2-1]) : FIv(0,0);
                    FIv b2 = (t.i1>0) ? fscale_int(t.i1, p1p[t.i2]*p2p[t.i1-1]) : FIv(0,0);
                    dA2 = fhalf(a2 + b2);
                }
                FIv se = sp[t.k]*ep[t.j];
                gp1 = gp1 + t.c*(se*dA1); gp2 = gp2 + t.c*(se*dA2);
            }
            if (t.j > 0) ge = ge + fscale_int(t.j, t.c * ((sp[t.k]*A)*ep[t.j-1]));
        }
        i128 e_s  = mul_ceil_S(max(abs128(gs.lo),  abs128(gs.hi)),  rs);
        i128 e_p1 = mul_ceil_S(max(abs128(gp1.lo), abs128(gp1.hi)), rp1);
        i128 e_p2 = mul_ceil_S(max(abs128(gp2.lo), abs128(gp2.hi)), rp2);
        i128 e_e  = mul_ceil_S(max(abs128(ge.lo),  abs128(ge.hi)),  re);
        i128 tot = q_c.hi + e_s + e_p1 + e_p2 + e_e;
        check_range(tot);
        return tot;
    }

    inline i128 eval_Q_taylor(const FIv& iv_s, const FIv& iv_p1, const FIv& iv_p2, const FIv& iv_e) const {
        i128 sc  = floor_shr(iv_s.lo + iv_s.hi, 1);
        i128 p1c = floor_shr(iv_p1.lo + iv_p1.hi, 1);
        i128 p2c = floor_shr(iv_p2.lo + iv_p2.hi, 1);
        i128 ec  = floor_shr(iv_e.lo + iv_e.hi, 1);
        i128 rs  = max(iv_s.hi - sc,  sc - iv_s.lo);
        i128 rp1 = max(iv_p1.hi - p1c, p1c - iv_p1.lo);
        i128 rp2 = max(iv_p2.hi - p2c, p2c - iv_p2.lo);
        i128 re  = max(iv_e.hi - ec,  ec - iv_e.lo);

        auto make_shift = [](i128 c, int deg, FIv M[6][6]) {
            FIv cp[6]; cp[0] = FIv(S_ONE, S_ONE);
            for (int p=1;p<=deg;++p) cp[p] = cp[p-1]*FIv(c,c);
            for (int j=0;j<=deg;++j) for (int k=0;k<=deg;++k)
                M[j][k] = (j<=k) ? fscale_int(COMB[k][j], cp[k-j]) : FIv(0,0);
        };
        FIv Ms[6][6], M1[6][6], M2[6][6], Me[6][6];
        make_shift(sc,5,Ms); make_shift(p1c,4,M1); make_shift(p2c,4,M2); make_shift(ec,4,Me);
        FIv A1[6][5][5][5], A2[6][5][5][5], A3[6][5][5][5], A4[6][5][5][5];
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            FIv acc(0,0);
            for (int k=a;k<6;++k) if (T_orig[k][i][j][l].lo!=0 || T_orig[k][i][j][l].hi!=0)
                acc = acc + T_orig[k][i][j][l]*Ms[a][k];
            A1[a][i][j][l]=acc;
        }
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            FIv acc(0,0); for (int k=i;k<5;++k) acc = acc + M1[i][k]*A1[a][k][j][l]; A2[a][i][j][l]=acc;
        }
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            FIv acc(0,0); for (int k=j;k<5;++k) acc = acc + M2[j][k]*A2[a][i][k][l]; A3[a][i][j][l]=acc;
        }
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            FIv acc(0,0); for (int k=l;k<5;++k) acc = acc + Me[l][k]*A3[a][i][j][k]; A4[a][i][j][l]=acc;
        }
        i128 ws[6], w1[5], w2[5], we[5];
        ws[0]=S_ONE; for (int k=1;k<6;++k) ws[k]=mul_ceil_S(ws[k-1], rs);
        w1[0]=S_ONE; for (int k=1;k<5;++k) w1[k]=mul_ceil_S(w1[k-1], rp1);
        w2[0]=S_ONE; for (int k=1;k<5;++k) w2[k]=mul_ceil_S(w2[k-1], rp2);
        we[0]=S_ONE; for (int k=1;k<5;++k) we[k]=mul_ceil_S(we[k-1], re);
        i128 tot = A4[0][0][0][0].hi;
        for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
            if (a==0&&i==0&&j==0&&l==0) continue;
            if ((a%2==0)&&(i%2==0)&&(j%2==0)&&(l%2==0) && A4[a][i][j][l].hi<=0) continue;
            i128 mag = max(abs128(A4[a][i][j][l].lo), abs128(A4[a][i][j][l].hi));
            if (mag == 0) continue;
            i128 w12 = mul_ceil_S(ws[a], w1[i]);
            i128 w34 = mul_ceil_S(w2[j], we[l]);
            i128 wp  = mul_ceil_S(w12, w34);
            tot += mul_ceil_S(mag, wp);
            check_range(tot);
        }
        return tot;
    }

    inline bool check_ov(const FIv& x1, const FIv& x2, const FIv& x3, const FIv& ct, const FIv& st,
                         int32_t d1q, int32_t d2q, int32_t d3q) const {
        // d_i = d_iq / 256 -> exact integer d_iq * 2^(SHIFT - 8)!
        i128 d_unit = ((i128)1) << (SHIFT - 8);
        i128 d1 = ((i128)d1q) * d_unit;
        i128 d2 = ((i128)d2q) * d_unit;
        i128 d3 = ((i128)d3q) * d_unit;
        FIv w1 = fhalf(x1) + FIv(d1, d1), w2 = fhalf(x2) + FIv(d2, d2), w3 = fhalf(x3) + FIv(d3, d3);
        FIv u1 = FIv(d1, d1) - fhalf(x1), u2 = FIv(d2, d2) - fhalf(x2), u3 = FIv(d3, d3) - fhalf(x3);
        FIv wv = w3*ct - w1*st;
        if (max(abs128(wv.lo), abs128(wv.hi)) >= hh_iv.lo) return false;
        FIv wxu = u1*st + u3*ct;
        if (max(abs128(wxu.lo), abs128(wxu.hi)) >= hh_iv.lo) return false;
        i128 quarter = S_ONE >> 2;
        FIv rv = fsqr(w1*ct + w3*st) + fsqr(w2);
        if (rv.hi >= quarter) return false;
        FIv ru = fsqr(u1*ct - u3*st) + fsqr(u2);
        if (ru.hi >= quarter) return false;
        return true;
    }

    void verify_node(const FIv& x1, const FIv& x2, const FIv& x3, const FIv& t, int depth) {
        if (depth > 80) { cerr << "REJECT: depth > 80\n"; exit(1); }
        uint8_t op = read_u8();
        if (op <= 3) {
            c_splits++;
            // Note: root box coordinates are exact dyadic multiples of 2^-8, so all midpoints down to depth 40
            // are EXACT integers in 2^-48 fixed-point! Even if odd, floor_shr + exact overlap [lo,m] U [m,hi]
            // STILL covers [lo, hi] completely with zero gap!
            if (op == 0) {
                i128 m = floor_shr(x1.lo + x1.hi, 1);
                if (!(m > x1.lo && m < x1.hi)) { cerr << "REJECT: degenerate split x1\n"; exit(1); }
                verify_node(FIv(x1.lo, m), x2, x3, t, depth+1);
                verify_node(FIv(m, x1.hi), x2, x3, t, depth+1);
            } else if (op == 1) {
                i128 m = floor_shr(x2.lo + x2.hi, 1);
                if (!(m > x2.lo && m < x2.hi)) { cerr << "REJECT: degenerate split x2\n"; exit(1); }
                verify_node(x1, FIv(x2.lo, m), x3, t, depth+1);
                verify_node(x1, FIv(m, x2.hi), x3, t, depth+1);
            } else if (op == 2) {
                i128 m = floor_shr(x3.lo + x3.hi, 1);
                if (!(m > x3.lo && m < x3.hi)) { cerr << "REJECT: degenerate split x3\n"; exit(1); }
                verify_node(x1, x2, FIv(x3.lo, m), t, depth+1);
                verify_node(x1, x2, FIv(m, x3.hi), t, depth+1);
            } else {
                i128 m = floor_shr(t.lo + t.hi, 1);
                if (!(m > t.lo && m < t.hi)) { cerr << "REJECT: degenerate split t\n"; exit(1); }
                verify_node(x1, x2, x3, FIv(t.lo, m), depth+1);
                verify_node(x1, x2, x3, FIv(m, t.hi), depth+1);
            }
            return;
        }
        FIv s, p1, p2, eta, ct, st;
        box_to_inv(x1, x2, x3, t, s, p1, p2, eta, ct, st);
        if (op == 0x10) {
            if (!(s.lo >= R2_iv.hi)) { cerr << "REJECT: Far leaf failed\n"; exit(1); }
            c_far++;
        } else if (op == 0x11) {
            if (!(s.hi < smin_iv.lo)) { cerr << "REJECT: Near leaf failed\n"; exit(1); }
            c_near++;
        } else if (op == 0x12) {
            if (!(eval_Q_fast(s, p1, p2, eta) <= 0)) { cerr << "REJECT: QFast leaf failed\n"; exit(1); }
            c_qf++;
        } else if (op == 0x13) {
            if (!(eval_Q_taylor(s, p1, p2, eta) <= 0)) { cerr << "REJECT: QTaylor leaf failed\n"; exit(1); }
            c_qt++;
        } else if (op == 0x14) {
            if (!check_ov(x1, x2, x3, ct, st, 0, 0, 0)) { cerr << "REJECT: OvMid leaf failed\n"; exit(1); }
            c_ovm++;
        } else if (op == 0x15) {
            int32_t d1q = read_i16_le(), d2q = read_i16_le(), d3q = read_i16_le();
            if (!check_ov(x1, x2, x3, ct, st, d1q, d2q, d3q)) { cerr << "REJECT: OvShift leaf failed\n"; exit(1); }
            c_ovs++;
        } else {
            cerr << "REJECT: unknown opcode " << (int)op << "\n"; exit(1);
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 3) { cerr << "usage: verify_shell_int128 <qrat.txt> <shell.btree>\n"; return 2; }
    VerifierInt V;
    ifstream fq(argv[1]);
    if (!fq) { cerr << "REJECT: cannot open qrat\n"; return 1; }
    string h_str, R2_str; int n_terms = 0;
    if (!(fq >> h_str >> R2_str >> n_terms)) { cerr << "REJECT: bad qrat header\n"; return 1; }
    if (n_terms <= 0 || n_terms > 256) { cerr << "REJECT: bad n_terms\n"; return 1; }
    BigUint h_num, h_den, r2_num, r2_den;
    parse_exact_pos_rat(h_str, h_num, h_den);
    parse_exact_pos_rat(R2_str, r2_num, r2_den);
    BigUint h_den2 = BigUint::mul(h_den, h_den);
    BigUint lhs_r2 = BigUint::mul(r2_num, h_den2);
    BigUint h_num2 = BigUint::mul(h_num, h_num);
    BigUint sum_h = h_den2; sum_h.add_inplace(h_num2);
    BigUint rhs_r2 = BigUint::mul(sum_h, r2_den);
    if (BigUint::cmp(lhs_r2, rhs_r2) < 0) { cerr << "REJECT: exact R2 < 1 + h^2\n"; return 1; }

    V.h_iv = parse_rational_fp(h_str);
    if (!(V.h_iv.lo > 0)) { cerr << "REJECT: non-positive h\n"; return 1; }
    V.hh_iv = fhalf(V.h_iv);
    V.R2_iv = parse_rational_fp(R2_str);
    FIv h_sq = fsqr(V.h_iv);
    FIv exp_R2 = FIv(S_ONE, S_ONE) + h_sq;
    if (exp_R2.hi > V.R2_iv.hi) V.R2_iv.hi = exp_R2.hi;
    V.smin_iv = (h_sq.hi < S_ONE) ? h_sq : ((h_sq.lo >= S_ONE) ? FIv(S_ONE, S_ONE) : FIv(h_sq.lo, S_ONE));

    for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) V.T_orig[a][i][j][l]=FIv(0,0);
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
        t.c = parse_rational_fp(cs);
        if (t.i1 == t.i2) V.T_orig[t.k][t.i1][t.i2][t.j] = V.T_orig[t.k][t.i1][t.i2][t.j] + t.c;
        else {
            FIv hc = fhalf(t.c);
            V.T_orig[t.k][t.i1][t.i2][t.j] = V.T_orig[t.k][t.i1][t.i2][t.j] + hc;
            V.T_orig[t.k][t.i2][t.i1][t.j] = V.T_orig[t.k][t.i2][t.i1][t.j] + hc;
        }
    }
    string extra_tok;
    if (fq >> extra_tok) { cerr << "REJECT: trailing tokens in qrat\n"; return 1; }

    ifstream fb(argv[2], ios::binary);
    if (!fb) { cerr << "REJECT: cannot open btree\n"; return 1; }
    char magic[8]; fb.read(magic, 8);
    if (!fb || string(magic, 8) != "CYL3BT01") { cerr << "REJECT: bad magic\n"; return 1; }
    uint32_t r0_16 = read_u32_le(fb);
    uint32_t tm_256 = read_u32_le(fb);
    uint64_t nb = read_u64_le(fb);
    if (!fb || r0_16 == 0 || r0_16 > 1024 || nb == 0 || nb > 500000000ULL) { cerr << "REJECT: bad header size\n"; return 1; }
    uint64_t tm = tm_256;
    if (!(tm < 256 && tm*tm + 512*tm >= 65536)) { cerr << "REJECT: TMAX too small\n"; return 1; }
    i128 R0_fp = ((i128)r0_16) << (SHIFT - 4);
    i128 TM_fp = ((i128)tm_256) << (SHIFT - 8);
    if (!(fsqr(FIv(R0_fp, R0_fp)).lo >= V.R2_iv.hi)) { cerr << "REJECT: R0^2 < R2\n"; return 1; }

    V.buf.resize(nb);
    fb.read((char*)V.buf.data(), nb);
    if (!fb) { cerr << "REJECT: truncated btree\n"; return 1; }
    char extra;
    if (fb.read(&extra, 1)) { cerr << "REJECT: trailing bytes\n"; return 1; }

    auto t0 = chrono::steady_clock::now();
    V.verify_node(FIv(0, R0_fp), FIv(0, R0_fp), FIv(0, R0_fp), FIv(0, TM_fp), 0);
    if (V.ptr != V.buf.size()) { cerr << "REJECT: unconsumed bytes\n"; return 1; }

    long long ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    long long tot = V.c_far + V.c_near + V.c_qf + V.c_qt + V.c_ovm + V.c_ovs;
    cout << "VERIFIED_PURE_INT128_ZERO_FLOAT: h=" << h_str << " R2=" << R2_str
         << " R0=" << r0_16 << "/16 TMAX=" << tm_256 << "/256 | leaves=" << tot << " splits=" << V.c_splits
         << " (Far=" << V.c_far << " Near=" << V.c_near << " QFast=" << V.c_qf << " QTaylor=" << V.c_qt
         << " OvMid=" << V.c_ovm << " OvSh=" << V.c_ovs << ") | time=" << (ms/1000) << "." << setw(3) << setfill((char)48) << (ms%1000) << "s" << endl;
    return 0;
}
