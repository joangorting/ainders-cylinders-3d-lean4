#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <cmath>
#include <algorithm>
#include <array>
#include <chrono>
#include <cfenv>
#include <cstdint>
#include <cstdlib>
#include <cstdio>

#pragma STDC FENV_ACCESS ON

using namespace std;

struct Iv {
    double lo, hi;
    Iv(double a = 0.0) : lo(a), hi(a) {}
    Iv(double a, double b) : lo(a), hi(b) {}
};

// Always called with FE_UPWARD active!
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

// Parse exact rational string "p/q" or "p" into guaranteed FE_UPWARD interval [lo, hi] containing p/q!
// Supports arbitrary-length decimal integers using base-10^9 chunked interval evaluation!
inline Iv parse_bigint_iv(const string& s) {
    bool neg = false;
    size_t pos = 0;
    if (pos < s.size() && s[pos] == 45) { neg = true; pos++; }
    else if (pos < s.size() && s[pos] == 43) { pos++; }
    Iv acc(0.0, 0.0);
    const Iv base(1000000000.0, 1000000000.0);
    while (pos < s.size()) {
        size_t len = min((size_t)9, s.size() - pos);
        double chunk = 0.0;
        double mult = 1.0;
        for (size_t i = 0; i < len; ++i) {
            chunk = chunk * 10.0 + (double)(s[pos + i] - 48);
            mult *= 10.0;
        }
        acc = acc * Iv(mult, mult) + Iv(chunk, chunk);
        pos += len;
    }
    return neg ? (-acc) : acc;
}

inline Iv parse_rational_iv(const string& s) {
    auto sl = s.find((char)47);
    if (sl == string::npos) return parse_bigint_iv(s);
    Iv num = parse_bigint_iv(s.substr(0, sl));
    Iv den = parse_bigint_iv(s.substr(sl + 1));
    // den > 0 always for canonical fractions!
    return iv_div_pos(num, den);
}

struct Term { int k, i1, i2, j; Iv c; double c_mid; };
vector<Term> Q_terms;
Iv T_orig[6][5][5][5];

static const int COMB[6][6] = {
    {1,0,0,0,0,0},{1,1,0,0,0,0},{1,2,1,0,0,0},
    {1,3,3,1,0,0},{1,4,6,4,1,0},{1,5,10,10,5,1}
};

struct Box4 { Iv x1, x2, x3, t; };

inline void box_to_invariants(const Box4& b, Iv& s, Iv& p1, Iv& p2, Iv& eta, Iv& ct, Iv& st) {
    double t0 = b.t.lo, t1 = b.t.hi;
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
    s  = sqr(b.x1) + sqr(b.x2) + sqr(b.x3);
    p1 = b.x1 * st + b.x3 * ct;
    p2 = b.x3 * ct - b.x1 * st;
}

// Fast heuristic scalar Q evaluation at box center (used ONLY for search branching, NEVER for proof!)
inline double eval_Q_scalar(double sc, double p1c, double p2c, double ec) {
    double sp[6], p1p[5], p2p[5], ep[5];
    sp[0]=p1p[0]=p2p[0]=ep[0]=1.0;
    for (int k=1;k<6;++k) sp[k]=sp[k-1]*sc;
    for (int k=1;k<5;++k) { p1p[k]=p1p[k-1]*p1c; p2p[k]=p2p[k-1]*p2c; ep[k]=ep[k-1]*ec; }
    double acc = 0.0;
    for (const auto& t : Q_terms) {
        double A = (t.i1 == t.i2) ? (p1p[t.i1]*p2p[t.i2]) : 0.5*(p1p[t.i1]*p2p[t.i2] + p1p[t.i2]*p2p[t.i1]);
        acc += t.c_mid * sp[t.k] * A * ep[t.j];
    }
    return acc;
}

// Rigorous 62-term centered-form upper bound on Q (using exact rational interval coefficients t.c!)
inline double eval_Q_fast(const Iv& iv_s, const Iv& iv_p1, const Iv& iv_p2, const Iv& iv_e) {
    double sc  = 0.5*(iv_s.lo + iv_s.hi), p1c = 0.5*(iv_p1.lo + iv_p1.hi);
    double p2c = 0.5*(iv_p2.lo + iv_p2.hi), ec = 0.5*(iv_e.lo + iv_e.hi);
    double rs  = max(iv_s.hi  + (-sc),  sc  + (-iv_s.lo));
    double rp1 = max(iv_p1.hi + (-p1c), p1c + (-iv_p1.lo));
    double rp2 = max(iv_p2.hi + (-p2c), p2c + (-iv_p2.lo));
    double re  = max(iv_e.hi  + (-ec),  ec  + (-iv_e.lo));

    Iv sc_iv(sc, sc), p1c_iv(p1c, p1c), p2c_iv(p2c, p2c), ec_iv(ec, ec);
    Iv spc[6], p1pc[5], p2pc[5], epc[5];
    spc[0]=p1pc[0]=p2pc[0]=epc[0]=Iv(1.0,1.0);
    for (int k=1;k<6;++k) spc[k] = spc[k-1]*sc_iv;
    for (int k=1;k<5;++k) { p1pc[k]=p1pc[k-1]*p1c_iv; p2pc[k]=p2pc[k-1]*p2c_iv; epc[k]=epc[k-1]*ec_iv; }

    Iv sp[6], p1p[5], p2p[5], ep[5];
    for (int k=0;k<6;++k) sp[k] = iv_pow(iv_s, k);
    for (int k=0;k<5;++k) { p1p[k]=iv_pow(iv_p1, k); p2p[k]=iv_pow(iv_p2, k); ep[k]=iv_pow(iv_e, k); }

    Iv q_c(0.0, 0.0), gs(0.0, 0.0), gp1(0.0, 0.0), gp2(0.0, 0.0), ge(0.0, 0.0);
    for (const auto& t : Q_terms) {
        Iv Ac = (t.i1 == t.i2) ? (p1pc[t.i1]*p2pc[t.i2]) : iv_scale(0.5, p1pc[t.i1]*p2pc[t.i2] + p1pc[t.i2]*p2pc[t.i1]);
        q_c = q_c + t.c * ((spc[t.k] * Ac) * epc[t.j]);

        Iv A = (t.i1 == t.i2) ? (p1p[t.i1]*p2p[t.i2]) : iv_scale(0.5, p1p[t.i1]*p2p[t.i2] + p1p[t.i2]*p2p[t.i1]);
        if (t.k > 0) gs = gs + (t.c * Iv((double)t.k, (double)t.k)) * ((sp[t.k-1] * A) * ep[t.j]);
        if (t.i1 > 0 || t.i2 > 0) {
            Iv dA1(0,0), dA2(0,0);
            if (t.i1 == t.i2) {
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
            Iv se = sp[t.k] * ep[t.j];
            gp1 = gp1 + t.c * (se * dA1);
            gp2 = gp2 + t.c * (se * dA2);
        }
        if (t.j > 0) ge = ge + (t.c * Iv((double)t.j, (double)t.j)) * ((sp[t.k] * A) * ep[t.j-1]);
    }
    double err = max(-gs.lo, gs.hi)*rs + max(-gp1.lo, gp1.hi)*rp1
               + max(-gp2.lo, gp2.hi)*rp2 + max(-ge.lo, ge.hi)*re;
    return q_c.hi + err;
}

// Rigorous full Taylor-shift upper bound on Q (using exact rational interval tensor T_orig!)
inline double eval_Q_taylor(const Iv& iv_s, const Iv& iv_p1, const Iv& iv_p2, const Iv& iv_e) {
    double sc  = 0.5*(iv_s.lo + iv_s.hi), p1c = 0.5*(iv_p1.lo + iv_p1.hi);
    double p2c = 0.5*(iv_p2.lo + iv_p2.hi), ec = 0.5*(iv_e.lo + iv_e.hi);
    double rs  = max(iv_s.hi  + (-sc),  sc  + (-iv_s.lo));
    double rp1 = max(iv_p1.hi + (-p1c), p1c + (-iv_p1.lo));
    double rp2 = max(iv_p2.hi + (-p2c), p2c + (-iv_p2.lo));
    double re  = max(iv_e.hi  + (-ec),  ec  + (-iv_e.lo));

    auto make_shift = [](double c, int deg, Iv M[6][6]) {
        Iv cp[6]; cp[0] = Iv(1.0, 1.0);
        for (int p = 1; p <= deg; ++p) cp[p] = cp[p-1] * Iv(c, c);
        for (int j = 0; j <= deg; ++j)
            for (int k = 0; k <= deg; ++k)
                M[j][k] = (j <= k) ? iv_scale((double)COMB[k][j], cp[k-j]) : Iv(0.0, 0.0);
    };
    Iv Ms[6][6], M1[6][6], M2[6][6], Me[6][6];
    make_shift(sc, 5, Ms); make_shift(p1c, 4, M1); make_shift(p2c, 4, M2); make_shift(ec, 4, Me);

    Iv A1[6][5][5][5];
    for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
        Iv acc(0,0);
        for (int k=a;k<6;++k) if (T_orig[k][i][j][l].lo != 0.0 || T_orig[k][i][j][l].hi != 0.0)
            acc = acc + T_orig[k][i][j][l] * Ms[a][k];
        A1[a][i][j][l] = acc;
    }
    Iv A2[6][5][5][5];
    for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
        Iv acc(0,0); for (int k=i;k<5;++k) acc = acc + M1[i][k]*A1[a][k][j][l]; A2[a][i][j][l]=acc;
    }
    Iv A3[6][5][5][5];
    for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) {
        Iv acc(0,0); for (int k=j;k<5;++k) acc = acc + M2[j][k]*A2[a][i][k][l]; A3[a][i][j][l]=acc;
    }
    Iv A4[6][5][5][5];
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
        if ((a%2==0)&&(i%2==0)&&(j%2==0)&&(l%2==0) && A4[a][i][j][l].hi <= 0.0) continue;
        double mag = max(-A4[a][i][j][l].lo, A4[a][i][j][l].hi);
        if (mag == 0.0) continue;
        tot = tot + mag * (((ws[a]*w1[i])*w2[j])*we[l]);
    }
    return tot;
}

// Rigorous overlap check using exact rational h_iv!
// Note: d1, d2, d3 are exact dyadic rationals int16 / 256 (exact IEEE-754 doubles!).
inline bool check_overlap_bisector(const Box4& b, const Iv& ct, const Iv& st, const Iv& hh_iv,
                                   double d1, double d2, double d3) {
    Iv half(0.5, 0.5);
    Iv w1 = half * b.x1 + Iv(d1, d1), w2 = half * b.x2 + Iv(d2, d2), w3 = half * b.x3 + Iv(d3, d3);
    Iv u1 = Iv(d1, d1) - half * b.x1, u2 = Iv(d2, d2) - half * b.x2, u3 = Iv(d3, d3) - half * b.x3;
    Iv wv = w3 * ct - w1 * st;
    if (max(-wv.lo, wv.hi) >= hh_iv.lo) return false;
    Iv wxu = u1 * st + u3 * ct;
    if (max(-wxu.lo, wxu.hi) >= hh_iv.lo) return false;
    Iv r_v = sqr(w1 * ct + w3 * st) + sqr(w2);
    if (r_v.hi >= 0.25) return false;
    Iv r_u = sqr(u1 * ct - u3 * st) + sqr(u2);
    if (r_u.hi >= 0.25) return false;
    return true;
}

inline double find_delta_bisector(double x1, double x2, double x3, double t, double h,
                                  int16_t& d1_q, int16_t& d2_q, int16_t& d3_q) {
    double denom = 1.0 + t*t;
    double c = (1.0 - t*t) / denom, s = (2.0 * t) / denom, hh = 0.5 * h;
    auto eval_d = [&](const array<double,3>& d) -> double {
        double w1 = 0.5*x1 + d[0], w2 = 0.5*x2 + d[1], w3 = 0.5*x3 + d[2];
        double u1 = d[0] - 0.5*x1, u2 = d[1] - 0.5*x2, u3 = d[2] - 0.5*x3;
        double f0 = fabs(w3*c - w1*s) / hh;
        double f1 = fabs(u1*s + u3*c) / hh;
        double rv = (w1*c + w3*s)*(w1*c + w3*s) + w2*w2;
        double ru = (u1*c - u3*s)*(u1*c - u3*s) + u2*u2;
        return max({f0, f1, 2.0*sqrt(rv), 2.0*sqrt(ru)});
    };
    double f0 = eval_d({0,0,0});
    if (f0 < 0.90) { d1_q=0; d2_q=0; d3_q=0; return f0; }
    array<array<double,3>,4> sim = {{{0,0,0},{0.18,0,0},{0,0.18,0},{0,0,0.18}}};
    array<double,4> fval;
    for (int i=0;i<4;++i) fval[i] = eval_d(sim[i]);
    for (int it=0; it<120; ++it) {
        int idx[4]={0,1,2,3};
        sort(idx, idx+4, [&](int a, int b){ return fval[a] < fval[b]; });
        int i0=idx[0], i2=idx[2], i3=idx[3];
        if (fval[i3] - fval[i0] < 1e-7) break;
        array<double,3> cen={0,0,0};
        for (int k=0;k<3;++k) for (int j=0;j<3;++j) cen[j] += sim[idx[k]][j]/3.0;
        array<double,3> xr; for (int j=0;j<3;++j) xr[j] = 2.0*cen[j] - sim[i3][j];
        double fr = eval_d(xr);
        if (fr < fval[i0]) {
            array<double,3> xe; for (int j=0;j<3;++j) xe[j] = 3.0*cen[j] - 2.0*sim[i3][j];
            double fe = eval_d(xe);
            if (fe < fr) { sim[i3]=xe; fval[i3]=fe; } else { sim[i3]=xr; fval[i3]=fr; }
        } else if (fr < fval[i2]) { sim[i3]=xr; fval[i3]=fr; }
        else {
            array<double,3> xc;
            if (fr < fval[i3]) { for (int j=0;j<3;++j) xc[j]=0.5*(cen[j]+xr[j]); }
            else               { for (int j=0;j<3;++j) xc[j]=0.5*(cen[j]+sim[i3][j]); }
            double fc = eval_d(xc);
            if (fc < min(fr, fval[i3])) { sim[i3]=xc; fval[i3]=fc; }
            else {
                for (int k=1;k<4;++k) {
                    int ik=idx[k]; for (int j=0;j<3;++j) sim[ik][j]=0.5*(sim[i0][j]+sim[ik][j]);
                    fval[ik]=eval_d(sim[ik]);
                }
            }
        }
    }
    int best=0; for (int i=1;i<4;++i) if (fval[i]<fval[best]) best=i;
    auto clamp_i16 = [](double v) -> int16_t {
        long r = lround(v * 256.0);
        if (r > 32000) r = 32000; if (r < -32000) r = -32000;
        return (int16_t)r;
    };
    d1_q = clamp_i16(sim[best][0]);
    d2_q = clamp_i16(sim[best][1]);
    d3_q = clamp_i16(sim[best][2]);
    return eval_d({d1_q/256.0, d2_q/256.0, d3_q/256.0});
}

// Recursive DFS to emit exact pre-order bytecode directly!
struct Stats { long long c_far=0, c_near=0, c_qf=0, c_qt=0, c_ovm=0, c_ovs=0, c_stuck=0; };
struct Viol { double s, p1, p2, e, q, ov; };

double G_h_f, G_min_w;
Iv G_hh_iv, G_R2_iv, G_smin_iv;
long long G_max_leaves;
bool G_emit;
vector<uint8_t> G_bytes;
vector<Viol> G_viols;
Stats G_st;

inline void emit_u8(uint8_t v) { if (G_emit) G_bytes.push_back(v); }
inline void emit_i16(int16_t v) {
    if (G_emit) {
        uint16_t u = (uint16_t)v;
        G_bytes.push_back((uint8_t)(u & 0xFF));
        G_bytes.push_back((uint8_t)((u >> 8) & 0xFF));
    }
}

void dfs(const Box4& b) {
    if (G_st.c_far+G_st.c_near+G_st.c_qf+G_st.c_qt+G_st.c_ovm+G_st.c_ovs+G_st.c_stuck >= G_max_leaves) {
        G_st.c_stuck++;
        return;
    }
    Iv iv_s, iv_p1, iv_p2, iv_e, ct, st_iv;
    box_to_invariants(b, iv_s, iv_p1, iv_p2, iv_e, ct, st_iv);

    if (iv_s.lo >= G_R2_iv.hi) { G_st.c_far++; emit_u8(0x10); return; }
    if (iv_s.hi < G_smin_iv.lo) { G_st.c_near++; emit_u8(0x11); return; }
    if (check_overlap_bisector(b, ct, st_iv, G_hh_iv, 0.0, 0.0, 0.0)) { G_st.c_ovm++; emit_u8(0x14); return; }

    double x1c = 0.5*(b.x1.lo+b.x1.hi), x2c = 0.5*(b.x2.lo+b.x2.hi);
    double x3c = 0.5*(b.x3.lo+b.x3.hi), tc  = 0.5*(b.t.lo +b.t.hi);
    double den = 1.0 + tc*tc, cv = (1.0 - tc*tc)/den, sv_t = 2.0*tc/den;
    double sc = x1c*x1c + x2c*x2c + x3c*x3c;
    double p1c = x1c*sv_t + x3c*cv, p2c = x3c*cv - x1c*sv_t, ec = cv*cv - sv_t*sv_t;
    double q_c = eval_Q_scalar(sc, p1c, p2c, ec);

    // Only run rigorous Q checks if center Q < 0! (Huge speedup!)
    if (q_c < 0.0) {
        if (eval_Q_fast(iv_s, iv_p1, iv_p2, iv_e) <= 0.0) { G_st.c_qf++; emit_u8(0x12); return; }
        if (q_c < -0.004 && eval_Q_taylor(iv_s, iv_p1, iv_p2, iv_e) <= 0.0) { G_st.c_qt++; emit_u8(0x13); return; }
    }

    int16_t d1_q=0, d2_q=0, d3_q=0;
    double ov_m = 999.0;
    if (q_c > -0.15) {
        ov_m = find_delta_bisector(x1c, x2c, x3c, tc, G_h_f, d1_q, d2_q, d3_q);
        if (ov_m < 1.0 && check_overlap_bisector(b, ct, st_iv, G_hh_iv, d1_q/256.0, d2_q/256.0, d3_q/256.0)) {
            G_st.c_ovs++;
            emit_u8(0x15); emit_i16(d1_q); emit_i16(d2_q); emit_i16(d3_q);
            return;
        }
    }

    double w[4] = {b.x1.hi-b.x1.lo, b.x2.hi-b.x2.lo, b.x3.hi-b.x3.lo, (b.t.hi-b.t.lo)*2.0};
    if (max({w[0], w[1], w[2], w[3]}) < G_min_w) {
        G_st.c_stuck++;
        if (G_viols.size() < 20000) {
            if (ov_m > 500.0) ov_m = find_delta_bisector(x1c, x2c, x3c, tc, G_h_f, d1_q, d2_q, d3_q);
            if (ov_m >= 0.96 && q_c > -0.025) {
                double sc_b = (ov_m < 1.0005) ? (1.0005 / ov_m) : 1.0;
                double bx1=x1c*sc_b, bx2=x2c*sc_b, bx3=x3c*sc_b;
                double bsv = bx1*bx1 + bx2*bx2 + bx3*bx3;
                double bp1 = bx1*sv_t + bx3*cv, bp2 = bx3*cv - bx1*sv_t;
                G_viols.push_back({bsv, bp1, bp2, ec, q_c, ov_m});
            }
        }
        return;
    }

    int dim = 0;
    for (int d=1;d<4;++d) if (w[d] > w[dim]) dim = d;
    emit_u8((uint8_t)dim);
    Box4 b1 = b, b2 = b;
    if (dim == 0) { double m = 0.5*(b.x1.lo+b.x1.hi); b1.x1.hi=m; b2.x1.lo=m; }
    else if (dim == 1) { double m = 0.5*(b.x2.lo+b.x2.hi); b1.x2.hi=m; b2.x2.lo=m; }
    else if (dim == 2) { double m = 0.5*(b.x3.lo+b.x3.hi); b1.x3.hi=m; b2.x3.lo=m; }
    else { double m = 0.5*(b.t.lo+b.t.hi); b1.t.hi=m; b2.t.lo=m; }
    dfs(b1);
    dfs(b2);
}

int main(int argc, char** argv) {
    if (argc < 6) {
        cerr << "usage: bisector_prover <Q_rat.txt> <viols.txt> <min_w> <max_leaves> <out_btree_or_NONE>\n";
        return 1;
    }
    fesetround(FE_UPWARD);
    ifstream fin(argv[1]);
    if (!fin) { cerr << "ERROR: cannot open qrat file\n"; return 1; }
    string h_str, R2_str; int n_terms = 0;
    if (!(fin >> h_str >> R2_str >> n_terms) || n_terms <= 0 || n_terms > 256) {
        cerr << "ERROR: invalid qrat header\n"; return 1;
    }
    Iv h_iv = parse_rational_iv(h_str);
    G_hh_iv = iv_scale(0.5, h_iv);
    G_R2_iv = parse_rational_iv(R2_str);
    G_h_f = 0.5 * (h_iv.lo + h_iv.hi);
    Iv h_sq = sqr(h_iv);
    G_smin_iv = (h_sq.hi < 1.0) ? h_sq : ((h_sq.lo >= 1.0) ? Iv(1.0, 1.0) : Iv(h_sq.lo, 1.0));

    Q_terms.resize(n_terms);
    for (int a=0;a<6;++a) for (int i=0;i<5;++i) for (int j=0;j<5;++j) for (int l=0;l<5;++l) T_orig[a][i][j][l]=Iv(0,0);
    for (int m=0;m<n_terms;++m) {
        string c_str;
        if (!(fin >> Q_terms[m].k >> Q_terms[m].i1 >> Q_terms[m].i2 >> Q_terms[m].j >> c_str)) {
            cerr << "ERROR: truncated qrat terms\n"; return 1;
        }
        if (Q_terms[m].k < 0 || Q_terms[m].k > 5 || Q_terms[m].i1 < 0 || Q_terms[m].i1 > 4 ||
            Q_terms[m].i2 < 0 || Q_terms[m].i2 > 4 || Q_terms[m].j < 0 || Q_terms[m].j > 4) {
            cerr << "ERROR: exponent out of bounds\n"; return 1;
        }
        Q_terms[m].c = parse_rational_iv(c_str);
        Q_terms[m].c_mid = 0.5 * (Q_terms[m].c.lo + Q_terms[m].c.hi);
        auto& t = Q_terms[m];
        if (t.i1 == t.i2) T_orig[t.k][t.i1][t.i2][t.j] = T_orig[t.k][t.i1][t.i2][t.j] + t.c;
        else {
            Iv hc = iv_scale(0.5, t.c);
            T_orig[t.k][t.i1][t.i2][t.j] = T_orig[t.k][t.i1][t.i2][t.j] + hc;
            T_orig[t.k][t.i2][t.i1][t.j] = T_orig[t.k][t.i2][t.i1][t.j] + hc;
        }
    }
    G_min_w = atof(argv[3]);
    G_max_leaves = atoll(argv[4]);
    string btree_path = argv[5];
    G_emit = (btree_path != "NONE");

    auto t0 = chrono::steady_clock::now();
    // Exact dyadic R0 = ceil(sqrt(R2.hi) * 16) / 16 (guaranteed R0^2 >= R2!)
    double R0_base = ceil(sqrt(G_R2_iv.hi) * 16.0) / 16.0;
    while (R0_base * R0_base < G_R2_iv.hi) R0_base += 1.0 / 16.0;
    double TMAX = 107.0 / 256.0; // > sqrt(2) - 1 = 0.41421356...

    Box4 root = {Iv(0.0, R0_base), Iv(0.0, R0_base), Iv(0.0, R0_base), Iv(0.0, TMAX)};
    dfs(root);

    fesetround(FE_TONEAREST);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    long long tot = G_st.c_far+G_st.c_near+G_st.c_qf+G_st.c_qt+G_st.c_ovm+G_st.c_ovs+G_st.c_stuck;
    cout << dt << " " << G_st.c_far << " " << G_st.c_near << " " << G_st.c_qf << " " << G_st.c_qt
         << " " << G_st.c_ovm << " " << G_st.c_ovs << " " << G_st.c_stuck << " " << tot
         << " " << G_bytes.size() << " " << R0_base << endl;

    ofstream fv(argv[2]);
    for (auto& v : G_viols)
        fv << v.s << " " << v.p1 << " " << v.p2 << " " << v.e << " " << v.q << " " << v.ov << "\n";

    if (G_emit) {
        if (G_st.c_stuck > 0) {
            cerr << "ERROR: " << G_st.c_stuck << " stuck boxes; refusing to emit incomplete btree\n";
            return 1;
        }
        string tmp_path = btree_path + ".tmp";
        ofstream fb(tmp_path, ios::binary);
        if (!fb) { cerr << "ERROR: cannot open temp output " << tmp_path << "\n"; return 1; }
        fb.write("CYL3BT01", 8);
        uint32_t r0_16 = (uint32_t)lround(R0_base * 16.0);
        uint32_t tm_256 = 107;
        uint64_t nb = (uint64_t)G_bytes.size();
        uint8_t hdr[16];
        for (int i = 0; i < 4; ++i) hdr[i] = (uint8_t)((r0_16 >> (8 * i)) & 0xFF);
        for (int i = 0; i < 4; ++i) hdr[4 + i] = (uint8_t)((tm_256 >> (8 * i)) & 0xFF);
        for (int i = 0; i < 8; ++i) hdr[8 + i] = (uint8_t)((nb >> (8 * i)) & 0xFF);
        fb.write((const char*)hdr, 16);
        fb.write((const char*)G_bytes.data(), G_bytes.size());
        fb.flush();
        if (!fb) { cerr << "ERROR: failed writing btree\n"; return 1; }
        fb.close();
        if (std::rename(tmp_path.c_str(), btree_path.c_str()) != 0) {
            cerr << "ERROR: atomic rename failed\n"; return 1;
        }
    }
    return (G_st.c_stuck == 0) ? 0 : 1;
}
