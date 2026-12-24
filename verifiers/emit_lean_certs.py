#!/usr/bin/env python3
"""Emit a Pure Lean 4 (v4.36.0) certificate module from an exact rational cylinder certificate JSON.

usage: emit_lean_certs.py CERT.json LeanModuleName [OUTPUT_DIR]

Pure Python standard library only. Nothing emitted here is trusted: the Lean kernel
replays every Fourier PSD, frequency-zero, and far-field SOS identity in exact Nat arithmetic.
"""
import json
import math
import operator
import os
import re
import sys
sys.dont_write_bytecode = True
from pathlib import Path
from decimal import Decimal
from fractions import Fraction as F
import gzip
import struct

HEADER = """/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CongruentCylinders.CertVerify
"""
PI_LOWER = F(314159265358979323846, 10**20)
PT = {(0, 0): [1], (1, 0): [-1, 0, 3], (2, 0): [3, 0, -30, 0, 35], (1, 1): [0, 1],
      (2, 1): [0, -3, 0, 7], (1, 2): [1], (2, 2): [-1, 0, 7], (2, 3): [0, 1], (2, 4): [1]}
MUL_FF = {"1": 0, "u": 1, "ge": 2, "gram": 3, "s1": 4}



_INT_STR_RE = re.compile(r"^(?:0|-?[1-9][0-9]*)$")
_RAT_STR_RE = re.compile(r"^(?:0|-?[1-9][0-9]*(?:/[1-9][0-9]*)?)$")

def exact_int(val, name):
    need(isinstance(val, int) and not isinstance(val, bool), f"{name} must be an exact JSON integer")
    return val

def parse_rat_str(val, name):
    need(isinstance(val, str) and _RAT_STR_RE.fullmatch(val) is not None, f"{name} must be a canonical rational string")
    if "/" in val:
        ns, ds = val.split("/")
        ni, di = int(ns), int(ds)
        need(di > 1 and math.gcd(abs(ni), di) == 1, f"{name} must be a reduced canonical rational string, got {val!r}")
    return F(val)

def parse_int_entry(val, name):
    if isinstance(val, int) and not isinstance(val, bool):
        return val
    need(isinstance(val, str) and _INT_STR_RE.fullmatch(val) is not None, f"{name} must be a canonical integer string")
    return int(val)

def check_finite_dec_or_num(val, name):
    if isinstance(val, Decimal):
        need(val.is_finite(), f"{name} must be a finite JSON number")
        return val
    need(isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val),
         f"{name} must be a finite JSON number")
    return val

def load_json_strict(path):
    def _no_dups(pairs):
        obj = {}
        for k, v in pairs:
            need(k not in obj, f"duplicate JSON key {k!r} in {path}")
            obj[k] = v
        return obj
    def _no_const(tok):
        raise SystemExit(f"emit_lean_certs: non-finite JSON constant {tok!r} in {path}")
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh, object_pairs_hook=_no_dups, parse_constant=_no_const, parse_float=Decimal)

def validate_cert_dict(d, expected_tag=None, expected_h=None, btree_gz_path=None):
    need(isinstance(d, dict), "certificate root must be a JSON object")
    for req in ("tag", "h", "L", "D", "r_a", "a", "R2", "R0_dyadic", "TMAX_num256",
                "p0_exact", "total_sos_blocks", "shell_stats", "basis", "c_mono_q", "charts"):
        need(req in d, f"missing required certificate field {req!r}")
    tag = d["tag"]
    need(isinstance(tag, str) and len(tag) > 0, "tag must be a non-empty string")
    if expected_tag is not None:
        need(tag == expected_tag, f"certificate tag {tag!r} != expected {expected_tag!r}")
    L = exact_int(d["L"], "L")
    D = exact_int(d["D"], "D")
    need(L == 2 and D == 5, f"expected L=2, D=5, got L={L}, D={D}")
    hq = parse_rat_str(d["h"], "h")
    if expected_h is not None:
        need(hq == expected_h, f"certificate height {hq} != expected {expected_h}")
    ra = parse_rat_str(d["r_a"], "r_a")
    a = parse_rat_str(d["a"], "a")
    r2 = parse_rat_str(d["R2"], "R2")
    p0_ex = parse_rat_str(d["p0_exact"], "p0_exact")
    need(hq > 0 and ra > 0 and a == ra * ra and p0_ex > 0, "invalid h, r_a, a, or p0_exact")
    need(r2 == F(1) + hq * hq, "R2 != 1 + h^2")
    need(exact_int(d["TMAX_num256"], "TMAX_num256") == 107, "TMAX_num256 must be 107")
    need(exact_int(d["total_sos_blocks"], "total_sos_blocks") == 31, "total_sos_blocks must be 31")
    r0_raw = check_finite_dec_or_num(d["R0_dyadic"], "R0_dyadic")
    r0 = F(r0_raw)
    need(r0.denominator in (1, 2, 4, 8, 16) and r0 > 0, f"R0_dyadic must be a positive 1/16 dyadic, got {r0_raw!r}")
    need(r0 * r0 >= r2, f"R0_dyadic^2 < R2: {r0}^2 < {r2}")
    for dk in ("bound_float", "gap_closure_pct", "t_slack", "min_dd_margin"):
        if dk in d:
            check_finite_dec_or_num(d[dk], dk)
    if "max_den_bits" in d:
        need(exact_int(d["max_den_bits"], "max_den_bits") > 0, "max_den_bits must be positive")
    ss = d["shell_stats"]
    need(isinstance(ss, dict), "shell_stats must be a JSON object")
    for sk in ("total_leaves", "far", "near", "q_fast", "q_taylor", "ov_mid", "ov_shift", "stuck", "btree_bytes"):
        need(sk in ss, f"missing shell_stats.{sk}")
        val_sk = exact_int(ss[sk], f"shell_stats.{sk}")
        need(val_sk >= 0, f"shell_stats.{sk} must be non-negative, got {val_sk}")
    need(ss["stuck"] == 0, f"shell_stats.stuck must be 0, got {ss['stuck']}")
    need(ss["total_leaves"] > 0 and ss["btree_bytes"] > 0, "shell_stats counts must be positive")
    leaf_sum = ss["far"] + ss["near"] + ss["q_fast"] + ss["q_taylor"] + ss["ov_mid"] + ss["ov_shift"]
    need(leaf_sum == ss["total_leaves"], f"shell_stats leaf sum {leaf_sum} != total_leaves {ss['total_leaves']}")
    if btree_gz_path is not None:
        need(os.path.isfile(btree_gz_path), f"missing required shell proof tree: {btree_gz_path}")
        with gzip.open(btree_gz_path, "rb") as fb:
            raw = fb.read()
        need(len(raw) >= 24 and raw[:8] == b"CYL3BT01", f"invalid btree header in {btree_gz_path}")
        r0_16, tm_256, nb = struct.unpack("<IIQ", raw[8:24])
        need(nb == len(raw) - 24 and nb == ss["btree_bytes"], f"btree payload size mismatch for {tag}")
        need(F(r0_16, 16) == r0, f"btree R0 ({F(r0_16, 16)}) != R0_dyadic ({r0}) for {tag}")
        need(tm_256 == 107, f"btree tm_256 ({tm_256}) != 107 for {tag}")
    basis = d["basis"]
    c_mono = d["c_mono_q"]
    need(isinstance(basis, list) and isinstance(c_mono, list) and len(basis) == 62 and len(c_mono) == 62,
         "basis/c_mono_q must have length 62")
    for idx_b, row in enumerate(basis):
        need(isinstance(row, list) and len(row) == 4, f"basis[{idx_b}] must be 4-list")
        k, i1, i2, j = [exact_int(ex, f"basis[{idx_b}][{idx_e}]") for idx_e, ex in enumerate(row)]
        need(0 <= k <= D and 0 <= i1 <= 2 * L and 0 <= i2 <= 2 * L and 0 <= j <= 2 * L,
             f"basis[{idx_b}] exponent out of range")
    c_vals = [parse_rat_str(cs, f"c_mono_q[{idx_c}]") for idx_c, cs in enumerate(c_mono)]
    p0_calc = sum(c for (k, i1, i2, j), c in zip(basis, c_vals) if k == 0 and i1 == 0 and i2 == 0)
    need(p0_calc == p0_ex, f"p0_exact mismatch: computed {p0_calc} != declared {p0_ex}")
    ch = d["charts"]
    need(isinstance(ch, dict) and set(ch.keys()) == {"Fourier_m0", "Fourier_m1", "Fourier_m2", "Fourier_m3", "Fourier_m4", "FarField"},
         "invalid chart keys")
    for m in range(5):
        blks = ch[f"Fourier_m{m}"]
        need(isinstance(blks, list) and len(blks) == 2, f"Fourier_m{m} must have 2 blocks")
        need([b.get("name") for b in blks] == [f"F_m{m}_G0", f"F_m{m}_G1"], f"unexpected Fourier_m{m} block names")
    return L, D, hq, ra, a

def need(cond, msg):
    if not cond:
        raise SystemExit("emit_lean_certs: " + msg)


def gen_mons(mw, me):
    return [(k, a, b, j) for k in range(mw // 2 + 1) for a in range(mw - 2 * k + 1)
            for b in range(mw - 2 * k - a + 1) for j in range(me + 1)]


def split_swap(mons):
    sp, sm = [], []
    for (k, a, b, j) in mons:
        if a == b:
            sp.append({(k, a, b, j): 1})
        elif a < b:
            sp.append({(k, a, b, j): 1, (k, b, a, j): 1})
            sm.append({(k, a, b, j): 1, (k, b, a, j): -1})
    return sp, sm


def single(mons):
    return [{m: 1} for m in mons]


def farfield_bases(L, D):
    tw, te = 2 * D, 2 * L
    ff = {}
    for g, gw, ge in [("1", 0, 0), ("u", 2, 0), ("ge", 0, 2), ("gram", 2, 2)]:
        if te < ge or tw < gw:
            continue
        mons = gen_mons((tw - gw) // 2, (te - ge) // 2)
        for cu in (0, 1):
            sp, sm = split_swap([x for x in mons if (x[1] + x[2]) % 2 == 0
                                 and (x[1] + x[3]) % 2 == cu])
            if sp:
                ff[f"FF_{g}_u{cu}_p"] = (g, sp)
            if sm:
                ff[f"FF_{g}_u{cu}_m"] = (g, sm)
        b2d = single([x for x in mons if (x[1] + x[2]) % 2 == 1 and (x[1] + x[3]) % 2 == 0])
        if b2d:
            ff[f"FF_{g}_2d"] = (g, b2d)
    mons_s1 = gen_mons((tw - 2) // 2, te // 2)
    bs00 = single([x for x in mons_s1 if (x[1] + x[2]) % 2 == 0 and (x[1] + x[3]) % 2 == 0])
    if bs00:
        ff["FF_s1_p00"] = ("s1", bs00)
    return ff


def laguerre2(p):
    return [F((-1) ** i * math.comb(p, i) * 2**i, math.factorial(i)) for i in range(p + 1)]


def fourier_basis(L, m, d):
    out = []
    for l in range((m + 1) // 2, L + 1):
        for p in range(d + 1):
            poly = {}
            for i, x in enumerate(laguerre2(p)):
                for e, y in enumerate(PT[(l, m)]):
                    if y:
                        c = x * math.factorial(d) * y
                        need(c.denominator == 1, "non-integral Laguerre basis")
                        poly[(i, e, 0, 0)] = int(c)
            out.append(poly)
    return out


def legendre(n):
    p = [F(0)] * (n + 1)
    for k in range(n // 2 + 1):
        p[n - 2 * k] = F((-1) ** k * math.comb(n, k) * math.comb(2 * n - 2 * k, n), 2**n)
    return p


def fourier_dc(Q, a):
    out = {}

    def moments(k, i1, i2):
        if i1 == 0 and i2 == 0:
            r = F(1)
            for q in range(k):
                r *= F(3 + 2 * q) / (2 * a)
            return {0: r}
        if i1 == 0:
            return moments(k, i2, 0)
        acc = {}

        def add(src, c, sh):
            for e, v in src.items():
                acc[e + sh] = acc.get(e + sh, F(0)) + c * v / (2 * a)
        if i1 >= 2:
            add(moments(k, i1 - 2, i2), i1 - 1, 0)
        if i2 >= 1:
            add(moments(k, i1 - 1, i2 - 1), i2, 1)
        if k >= 1:
            add(moments(k - 1, i1, i2), 2 * k, 0)
        return acc
    for (k, i1, i2, j), c in Q.items():
        for e, v in moments(k, i1, i2).items():
            out[e + j] = out.get(e + j, F(0)) + c * v
    return out


def dc_blocks(q, L):
    rem = [q.get(j, F(0)) for j in range(2 * L + 1)]
    need(all(v == 0 for j, v in q.items() if j > 2 * L), "unexpected degree in eta")
    rem[0] -= 1
    blocks = []
    for l in range(L, -1, -1):
        P = legendre(2 * l)
        c = rem[2 * l] / P[2 * l]
        for j, x in enumerate(P):
            rem[j] -= c * x
        need(c >= 0, f"frequency-zero dominance fails in degree {2 * l}")
        if c == 0:
            continue
        for m in range(2 * l + 1):
            lead = P[2 * l] * math.perm(2 * l, m)
            k = lead / PT[(l, m)][-1]
            f = F((1 if m == 0 else 2) * math.factorial(2 * l - m), math.factorial(2 * l + m))
            basis = [{(0, e, 0, 0): y for e, y in enumerate(PT[(l, m)]) if y}]
            blocks.append((c * f * k * k, 2 * m, basis, 1, 1, [[1]], [[0]]))
    need(all(x == 0 for x in rem), "frequency-zero part is not even in eta")
    return blocks


def integral(blocks):
    m = math.lcm(*[b[0].denominator for b in blocks])
    return m, [(int(b[0] * m),) + b[1:] for b in blocks]


def strip_zeros(row):
    k = len(row)
    while k and row[k - 1] == 0:
        k -= 1
    return row[:k]


def dominant(W, R, S2, C):
    for i, (w, r) in enumerate(zip(W, R)):
        e = [S2 * x - C * sum(map(operator.mul, r, q)) for x, q in zip(w, R)]
        if 2 * sum(abs(x) for j, x in enumerate(e) if j != i) > e[i]:
            return False
    return True


def rescale(W, R, S):
    top = max(abs(x) for r in R for x in r).bit_length()
    for t in range(S.bit_length() - top, S.bit_length() + 1):
        num, den = 2 ** max(t, 0), S * 2 ** max(-t, 0)
        Q = [[(2 * x * num + den) // (2 * den) for x in r] for r in R]
        S2, C = 4 ** max(t, 0), 4 ** max(-t, 0)
        if dominant(W, Q, S2, C):
            return S2, C, [strip_zeros(r) for r in Q]
    need(dominant(W, R, S * S, 1), "Gram matrix not certified by its factor")
    return S * S, 1, [strip_zeros(r) for r in R]


def convert(blk, basis, sel, weight):
    n = len(basis)
    need(isinstance(blk, dict), "block must be a JSON object")
    bname = blk.get("name", "Fourier")
    for req_b in ("m", "S", "D_G", "W", "R"):
        need(req_b in blk, f"missing {req_b!r} in {bname}")
    if "margin" in blk:
        check_finite_dec_or_num(blk["margin"], f"{bname}.margin")
    need(isinstance(blk.get("W"), list) and isinstance(blk.get("R"), list), f"missing W/R lists in {bname}")
    need(len(blk["W"]) == n and len(blk["R"]) == n, f"block size mismatch in {bname}")
    need("m" in blk, f"missing m in {bname}")
    need(exact_int(blk["m"], f"{bname}.m") == n, f"m != dim in {bname}")
    for i, r in enumerate(blk["W"]):
        need(isinstance(r, list) and len(r) == n, f"W row {i} length mismatch in {bname}")
    for i, r in enumerate(blk["R"]):
        need(isinstance(r, list) and len(r) == n, f"R row {i} length mismatch in {bname}")
    W = [[parse_int_entry(x, f"{bname}.W") for x in r] for r in blk["W"]]
    for i in range(n):
        for j in range(i + 1, n):
            need(W[i][j] == W[j][i], f"asymmetric W[{i}][{j}] != W[{j}][{i}] in {bname}")
    R = [[parse_int_entry(x, f"{bname}.R") for x in r] for r in blk["R"]]
    S_val = parse_int_entry(blk["S"], f"{bname}.S")
    DG_val = parse_int_entry(blk["D_G"], f"{bname}.D_G")
    need(S_val > 0 and DG_val > 0, f"non-positive S or D_G in {bname}")
    S2, C, R = rescale(W, [list(c) for c in zip(*R)], S_val)
    return (weight / DG_val, sel, basis, S2, C, W, R)


def sn(x):
    return f".p {x}" if x >= 0 else f".m {-x}"


def lean_mat(M):
    return "[" + ",\n    ".join("[" + ", ".join(map(sn, r)) + "]" for r in M) + "]"


def lean_basis(B):
    return "[" + ",\n    ".join(
        "[" + ", ".join(f"({sn(c)}, {k}, {a}, {b}, {j})" for (k, a, b, j), c in sorted(P.items()))
        + "]" for P in B) + "]"


def lean_p4(Q):
    def lvl(items, depth):
        if depth == 4:
            return sn(items.get((), 0))
        if not items:
            return "[]"
        top = max(k[0] for k in items)
        return "[" + ", ".join(lvl({k[1:]: v for k, v in items.items() if k[0] == i}, depth + 1)
                               for i in range(top + 1)) + "]"
    return lvl({k: v for k, v in Q.items() if v}, 0)


def wrap(s, width=98):
    out = []
    for line in s.split("\n"):
        ind = " " * (len(line) - len(line.lstrip()))
        cur = ""
        for tok in line.split(" "):
            if cur.strip() and len(cur) + 1 + len(tok) > width:
                out.append(cur)
                cur = ind + "  " + tok
            else:
                cur = cur + " " + tok if cur else tok
        out.append(cur)
    return "\n".join(out)


def main():
    need(len(sys.argv) in (3, 4), __doc__)
    path, module = sys.argv[1:3]
    outdir = sys.argv[3] if len(sys.argv) == 4 else str(
        Path(__file__).resolve().parents[1] / "lean_repo" / "CongruentCylinders")
    os.makedirs(outdir, exist_ok=True)
    need(module.isidentifier(), "bad module name")
    d = load_json_strict(path)
    L, D, hq, ra, a = validate_cert_dict(d)
    need(L in (1, 2) and D >= 1, "need L in {1, 2} and D >= 1")
    need(hq > 0 and ra > 0 and a == ra * ra, "bad parameters")
    Q = {}
    for (k, i1, i2, j), c in zip(d["basis"], map(F, d["c_mono_q"]), strict=True):
        for key in ((k, i1, i2, j), (k, i2, i1, j)):
            Q[key] = Q.get(key, F(0)) + c / 2
    Dc = math.lcm(*[c.denominator for c in Q.values()])
    Qi = {k: int(c * Dc) for k, c in Q.items()}
    p0 = sum(c for (k, i1, i2, j), c in Qi.items() if k == i1 == i2 == 0)
    need(p0 > 0, "kernel is not positive at the origin")
    hat_scale = Dc * (4 * ra.numerator**2) ** D
    ch = d["charts"]

    fb = []
    for m in range(2 * L + 1):
        blks = ch[f"Fourier_m{m}"]
        need(len(blks) == 2, "expected two radial blocks per azimuthal order")
        for eps, blk in enumerate(blks):
            deg = (D - eps) // 2
            fb.append(convert(blk, fourier_basis(L, m, deg), 2 * m + eps,
                              F(hat_scale * (2 if eps else 1), math.factorial(deg) ** 2)))

    db = [(w * hat_scale,) + rest for (w, *rest) in
          ((b[0], *b[1:]) for b in dc_blocks(fourier_dc(Q, a), L))
          for rest in [tuple(rest)]]

    r2d = hq.denominator ** 2
    clear_ff = {"gram": r2d, "s1": r2d}
    ff_bases = farfield_bases(L, D)
    need(sorted(b["name"] for b in ch["FarField"]) == sorted(ff_bases.keys()),
         "FarField: unexpected block names")
    ffb = [convert(b, ff_bases[b["name"]][1], MUL_FF[ff_bases[b["name"]][0]],
                   F(Dc * (r2d ** D), 8 * clear_ff.get(ff_bases[b["name"]][0], 1)))
           for b in ch["FarField"]]

    num = hq * (ra ** 3) * F(p0, Dc) / 4
    U = math.isqrt(math.floor(num * num * 10**18 / PI_LOWER))
    while num * num * 10**18 > U * U * PI_LOWER:
        U += 1

    ns = module
    out = [HEADER, f"""/-!
# Certificate for `h = {hq}` (harmonic degree `L = {L}`, radial degree `D = {D}`, `√a = {ra}`)

Generated by `emit_lean_certs.py`. The data are untrusted; every Fourier PSD, frequency-zero,
and far-field SOS identity is replayed by the Lean kernel in exact `Nat` arithmetic.
-/

@[expose] public section

namespace CongruentCylinders.{ns}

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
"""]
    lists, mults, total = {}, {}, 0
    for fam, blocks in (("F", fb), ("D", db), ("FF", ffb)):
        mults[fam], blocks = integral(blocks) if blocks else (1, [])
        names = []
        for i, (s, g, B, S2, C, W, R) in enumerate(blocks):
            n = f"b{fam}_{i}"
            names.append(n)
            total += 1
            out.append(wrap(f"noncomputable def {n} : Blk where\n  s := {s}\n  g := {g}\n  B := {lean_basis(B)}\n"
                            f"  S2 := {S2}\n  C := {C}\n  W := {lean_mat(W)}\n  R := {lean_mat(R)}\n"))
            out.append(f"lemma {n}_ok : {n}.ok = true := by decide +kernel\n")
        lists[fam] = names
        out.append(wrap(f"noncomputable def l{fam} : List Blk :=\n  [{', '.join(names)}]\n"))
        lem = "".join(f"    {n}_ok,\n" for n in names)
        out.append(f"lemma l{fam}_ok : blksOK l{fam} = true := by\n  simp only [l{fam}, blksOK,\n"
                   + lem + "    ite_true]\n")
    out.append(wrap(f"""/-- The assembled certificate. -/
noncomputable def cert : Cert where
  hn := {hq.numerator}
  hd := {hq.denominator}
  rn := {ra.numerator}
  rd := {ra.denominator}
  Dc := {Dc}
  M := {D}
  p0 := {p0}
  Q := {lean_p4(Qi)}
  mF := {mults['F']}
  F := lF
  mD := {mults['D']}
  D := lD
  mFF := {mults['FF']}
  FF := lFF
"""))
    for c in ("P", "F", "D", "FF"):
        out.append(f"lemma ok{c} : cert.ok{c} = true := by decide +kernel\n")
    if hq.denominator == 1:
        real_h, div_one = f"({hq.numerator} : ℝ)", ", div_one"
    else:
        real_h, div_one = f"(({hq.numerator} : ℝ) / {hq.denominator})", ""
    out.append(f"""lemma okU : cert.okU {U} = true := by decide +kernel

/-- Explicit real polynomial `Q(s, p₁, p₂, η)` matching `qrat` coefficient-by-coefficient. -/
noncomputable def Qeval (s p₁ p₂ η : ℝ) : ℝ :=
  p4Ev s p₁ p₂ η cert.Q / ({Dc} : ℝ)

/-- `deltaCong ({hq}) ≤ {U} / 10⁹` given `BisectorShellNonpos ({hq}) Qeval`. -/
theorem bound (hshell : BisectorShellNonpos {real_h} Qeval) :
    deltaCong {real_h} ≤ ({U} : ENNReal) / 1000000000 := by
  have hEq : ((cert.hn : ℝ) / cert.hd) = {real_h} := by
    norm_num [cert]
  have hshell' : BisectorShellNonpos ((cert.hn : ℝ) / cert.hd)
      (fun s p₁ p₂ η => p4Ev s p₁ p₂ η cert.Q) := by
    rw [hEq]
    intro x₁ x₂ x₃ t hx₁ hx₂ hx₃ ht₀ ht₁
    dsimp only
    intro hs hd
    have hDc : (0 : ℝ) < ({Dc} : ℝ) := by norm_num
    have hq := hshell x₁ x₂ x₃ t hx₁ hx₂ hx₃ ht₀ ht₁ hs hd
    simp only [Qeval] at hq
    have hm := mul_nonpos_of_nonpos_of_nonneg hq hDc.le
    rwa [div_mul_cancel₀ _ hDc.ne'] at hm
  have h := deltaCong_le_of_cert cert {U} okP lF_ok lD_ok lFF_ok okF okD okFF okU hshell'
  rwa [hEq] at h

end CongruentCylinders.{ns}
""")
    target = os.path.join(outdir, module + ".lean")
    with open(target, "w") as fh:
        fh.write("\n".join(out))
    print(f"{target}: h={hq} L={L} D={D} blocks={total} U={U}/10^9 "
          f"size={os.path.getsize(target)}")


if __name__ == "__main__":
    main()
