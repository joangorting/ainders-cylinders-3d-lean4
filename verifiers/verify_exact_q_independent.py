#!/usr/bin/env python3
"""Independent Zero-Dependency Pure-Python Exact-Q Auditor for Finite Congruent 3D Cylinders.

Uses ONLY Python standard library (fractions.Fraction, math, json, struct, random) — ZERO NumPy,
ZERO SciPy, ZERO CVXPY. Independently verifies for every certificate:
  1. Exact agreement between cert_<tag>_L2D5.json and qrat_<tag>.txt (h, R2 == 1 + h^2, all 62 c_q).
  2. Exact Fourier transform Q_hat via Gaussian moments / Hermite expansion in Fraction.
  3. Exact frequency-zero DC Legendre nonnegativity (Q_hat_ell(0) >= 0, implying sum_{p,q}(Q_hat(0;u_p,u_q)-1) >= 0).
  4. Zero nonzero residual coefficients across ALL 5 Fourier PSD charts (m = 0..4, 10 blocks) AND Far-Field
     Putinar SOS (s = u + 1 + h^2, 21 blocks, 146 identities).
  5. Exact integer CholeskyNat diagonal dominance (E_ii >= sum_{j!=i} |E_ij|) on ALL 31/31 PSD blocks.
  6. Exact density ceiling U / 10^9 verified against pi > 3.14159265358979323846.
  7. Complete structural parse of shell_<tag>.btree (magic CYL3BT01, exact byte consumption,
     TMAX = 107/256 > sqrt(2)-1, R0^2 >= 1 + h^2) + stratified exact-Fraction replay of sampled
     leaves across all 6 leaf opcodes (both QFast and QTaylor leaves are independently re-verified using exact-Fraction degree-(5,4,4,4) Taylor enclosure).
"""
import gzip
import hashlib
import re
import json
import math
import os
import random
import struct
import sys
from decimal import Decimal
from fractions import Fraction as F


def check(cond, *msgs):
    if not cond:
        msg = " | ".join(str(m) for m in msgs) if msgs else "verification check failed"
        raise RuntimeError(f"AUDIT_FAILURE: {msg}")

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()

EXPECTED_SUITE = {
    "h3_4":   (F(3, 4),   960232252),
    "h9_10":  (F(9, 10),  943955507),
    "h1":     (F(1, 1),   946125014),
    "h11_10": (F(11, 10), 953202547),
    "h5_4":   (F(5, 4),   971719681),
}

EXPECTED_CHALLENGE_SHA256 = "67aa79e141bb3d00821d40c159b696831295b035387183a38264aec4e60266c1"
EXPECTED_DEFS_SHA256      = "205e92d53224b9d96d50ea6b670fde2f38e5627d7a8ae88071565f07a0b17a18"


def _strip_lean_comments_strict(text, lean_path):
    # Strip nested Lean block comments /- ... -/ and line comments -- ...,
    # and reject string literals (") or guillemet-quoted identifiers (« ») anywhere in code
    # (Challenge.lean and Defs.lean contain neither; forbidding them eliminates lexer-confusion decoys).
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text[i:i+2] == "--":
            nl = text.find("\n", i)
            if nl < 0:
                break
            out.append("\n")
            i = nl + 1
        elif text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            ch = text[i]
            check(ch not in ('"', "«", "»"), f"forbidden quote/guillemet character {ch!r} in {lean_path}")
            out.append(ch)
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    check(depth == 0, f"unclosed Lean block comment in {lean_path}")
    stripped = "".join(out)
    # Token-level checks across the ENTIRE file (not just start-of-line!)
    check("_root_" not in stripped, f"forbidden _root_ qualifier in {lean_path}")
    check(len(re.findall(r"\bsection\b", stripped)) == 1 and re.search(r"(?m)^@\[expose\]\s+public\s+section\s*$", stripped) is not None, f"unexpected section keyword in {lean_path}")
    all_ns = re.findall(r"\bnamespace\b", stripped)
    all_end = re.findall(r"\bend\b", stripped)
    ns_opens = re.findall(r"\bnamespace\s+(\S+)", stripped)
    ns_ends = re.findall(r"\bend\s+(\S+)", stripped)
    check(len(all_ns) == 1 and len(all_end) == 1 and ns_opens == ["CongruentCylinders"] and ns_ends == ["CongruentCylinders"],
          f"unexpected namespace/end tokens in {lean_path}: ns={all_ns} end={all_end} opens={ns_opens} ends={ns_ends}")
    elab_hits = re.findall(r"\b(?:instance|OfNat|macro|macro_rules|syntax|elab|notation|infix|infixl|infixr|prefix|postfix|local)\b", stripped)
    check(len(elab_hits) == 0, f"forbidden elaboration-override token(s) {elab_hits} in {lean_path}")
    check(len(re.findall(r"\bscoped\b", stripped)) == 1 and re.search(r"(?m)^open\s+scoped\s+ENNReal\s+RealInnerProductSpace\s*$", stripped) is not None,
          f"unexpected scoped keyword in {lean_path}")
    return stripped

def verify_lean_qrat_link(lean_path, tag, expected_h, expected_U, qrat_txt):
    check(os.path.isfile(lean_path), f"missing Lean file: {lean_path}")
    raw_src = open(lean_path, "r", encoding="utf-8").read()
    src = _strip_lean_comments_strict(raw_src, lean_path)

    # Strict full-declaration check: coeffs_<tag> must appear EXACTLY ONCE and consist SOLELY of the exact list literal
    decl_pat = re.compile(rf"\bdef\s+coeffs_{re.escape(tag)}\b")
    matches = list(decl_pat.finditer(src))
    check(len(matches) == 1, f"expected exactly 1 def coeffs_{tag} in {lean_path}, found {len(matches)}")
    any_decl = re.findall(rf"\b(?:def|abbrev|theorem|lemma|opaque|axiom)\s+coeffs_{re.escape(tag)}\b", src)
    check(len(any_decl) == 1, f"duplicate or decoy declaration for coeffs_{tag} in {lean_path}")
    start = matches[0].start()
    next_decl = re.search(
        r"(?m)^(?:def|theorem|lemma|structure|inductive|abbrev|noncomputable|private|protected|namespace|end|section|import|open|#)\b",
        src[matches[0].end():]
    )
    decl_block = src[start:(matches[0].end() + next_decl.start()) if next_decl else len(src)].strip()

    full_m = re.fullmatch(
        rf"def\s+coeffs_{re.escape(tag)}\s*:\s*List\s*\(\s*ℤ\s*×\s*ℕ\s*×\s*ℕ\s*×\s*ℕ\s*×\s*ℕ\s*×\s*ℕ\s*\)\s*:=\s*\[(.*)\]",
        decl_block, re.S
    )
    check(full_m is not None, f"non-canonical or trailing syntax in def coeffs_{tag} in {lean_path}")

    inner = full_m.group(1).strip()
    check(len(inner) > 0, f"empty coeffs_{tag} list in {lean_path}")
    # Strictly consume every character inside [...] as comma-separated exact 6-tuples
    tuple_re = re.compile(r"\(\s*(-?\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)")
    lean_terms = []
    pos = 0
    n_in = len(inner)
    while pos < n_in:
        while pos < n_in and inner[pos].isspace():
            pos += 1
        tm = tuple_re.match(inner, pos)
        check(tm is not None, f"unexpected syntax at offset {pos} inside coeffs_{tag} in {lean_path}: {inner[pos:pos+40]!r}")
        num, den, k, i1, i2, j = [int(x) for x in tm.groups()]
        check(den > 0, f"non-positive denominator in {lean_path} coeffs_{tag}")
        lean_terms.append((k, i1, i2, j, F(num, den)))
        pos = tm.end()
        while pos < n_in and inner[pos].isspace():
            pos += 1
        if pos < n_in:
            check(inner[pos] == ",", f"expected comma between tuples in coeffs_{tag} in {lean_path}")
            pos += 1
            while pos < n_in and inner[pos].isspace():
                pos += 1
            check(pos < n_in, f"trailing comma in coeffs_{tag} in {lean_path}")

    qlines = [ln.strip() for ln in open(qrat_txt, "r", encoding="utf-8") if ln.strip()]
    hdr = qlines[0].split()
    check(len(hdr) == 3, f"bad qrat header in {qrat_txt}")
    hq_q, r2_q, n_terms = F(hdr[0]), F(hdr[1]), int(hdr[2])
    check(hq_q == expected_h, f"h mismatch qrat vs expected for {tag}")
    check(r2_q == F(1) + expected_h * expected_h, f"R2 mismatch qrat for {tag}")
    check(len(qlines) == 1 + n_terms, f"qrat term count mismatch for {tag}")
    qrat_terms = []
    for ln in qlines[1:]:
        parts = ln.split()
        check(len(parts) == 5, f"bad qrat term line in {qrat_txt}")
        qrat_terms.append((int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3]), F(parts[4])))
    check(lean_terms == qrat_terms, f"EXACT POLYNOMIAL MISMATCH between {lean_path} coeffs_{tag} and {qrat_txt}")

    if os.path.basename(lean_path) == "Challenge.lean":
        thm_hits = list(re.finditer(rf"(?m)^theorem\s+upper_bound_{re.escape(tag)}\b", src))
        check(len(thm_hits) == 1, f"expected exactly 1 theorem upper_bound_{tag} in {lean_path}, found {len(thm_hits)}")
        t_start = thm_hits[0].start()
        t_next = re.search(r"(?m)^(?:def|theorem|lemma|end|namespace)\b", src[thm_hits[0].end():])
        t_block = src[t_start:(thm_hits[0].end() + t_next.start()) if t_next else len(src)].strip()
        thm_m = re.fullmatch(
            rf"theorem\s+upper_bound_{re.escape(tag)}\s*\(hshell\s*:\s*BisectorShellNonpos\s*\(([^\n]+?)\)\s*\(evalMonoList\s+coeffs_{re.escape(tag)}\)\)\s*:\s*deltaCong\s*\(([^\n]+?)\)\s*≤\s*\((\d+)\s*:\s*ℝ≥0∞\)\s*/\s*1000000000\s*:=\s*by\s+sorry",
            t_block, re.S
        )
        check(thm_m is not None, f"non-canonical theorem upper_bound_{tag} in {lean_path}")
        h1_s = re.sub(r"\s*:\s*ℝ", "", thm_m.group(1)).replace("(", "").replace(")", "").replace(" ", "")
        h2_s = re.sub(r"\s*:\s*ℝ", "", thm_m.group(2)).replace("(", "").replace(")", "").replace(" ", "")
        check(F(h1_s) == expected_h and F(h2_s) == expected_h, f"theorem h mismatch in Challenge.lean for {tag}")
        check(int(thm_m.group(3)) == expected_U, f"theorem U mismatch in Challenge.lean for {tag}: {thm_m.group(3)} != {expected_U}")
    return len(lean_terms)


_INT_STR_RE = re.compile(r"^(?:0|-?[1-9][0-9]*)$")
_RAT_STR_RE = re.compile(r"^(?:0|-?[1-9][0-9]*(?:/[1-9][0-9]*)?)$")

def exact_int(val, name):
    check(isinstance(val, int) and not isinstance(val, bool), f"{name} must be an exact JSON integer")
    return val

def parse_int_entry(val, name):
    if isinstance(val, int) and not isinstance(val, bool):
        return val
    check(isinstance(val, str) and _INT_STR_RE.fullmatch(val) is not None, f"{name} must be a canonical integer string")
    return int(val)

def parse_rat_str(val, name):
    check(isinstance(val, str) and _RAT_STR_RE.fullmatch(val) is not None, f"{name} must be a canonical rational string")
    if "/" in val:
        ns, ds = val.split("/")
        ni, di = int(ns), int(ds)
        check(di > 1 and math.gcd(abs(ni), di) == 1, f"{name} must be a reduced canonical rational string, got {val!r}")
    return F(val)

def check_finite_num(val, name):
    if isinstance(val, Decimal):
        check(val.is_finite(), f"{name} must be a finite JSON number")
        return
    check(isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(val),
          f"{name} must be a finite JSON number")


def load_json_no_dups(path):
    def _hook(pairs):
        obj = {}
        for k, v in pairs:
            check(k not in obj, f"duplicate JSON key {k!r} in {path}")
            obj[k] = v
        return obj
    def _bad_const(c):
        raise RuntimeError(f"AUDIT_FAILURE: non-finite JSON constant {c!r} in {path}")
    with open(path, "r", encoding="utf-8") as fh:
        return json.load(fh, object_pairs_hook=_hook, parse_constant=_bad_const, parse_float=Decimal)

PI_LOWER = F(314159265358979323846, 10**20)
PT = {(0, 0): [1], (1, 0): [-1, 0, 3], (2, 0): [3, 0, -30, 0, 35], (1, 1): [0, 1],
      (2, 1): [0, -3, 0, 7], (1, 2): [1], (2, 2): [-1, 0, 7], (2, 3): [0, 1], (2, 4): [1]}


def pq_mul(A, B):
    C = {}
    for (k1, a1, b1, j1), v1 in A.items():
        if not v1:
            continue
        for (k2, a2, b2, j2), v2 in B.items():
            if not v2:
                continue
            key = (k1 + k2, a1 + a2, b1 + b2, j1 + j2)
            nv = C.get(key, F(0)) + v1 * v2
            if nv == 0:
                C.pop(key, None)
            else:
                C[key] = nv
    return C


def pq_add(A, B, sc=F(1)):
    C = dict(A)
    for k, v in B.items():
        if not v:
            continue
        nv = C.get(k, F(0)) + sc * v
        if nv == 0:
            C.pop(k, None)
        else:
            C[k] = nv
    return C


def pq_pow(A, n):
    R = {(0, 0, 0, 0): F(1)}
    for _ in range(n):
        R = pq_mul(R, A)
    return R


def sym_d4(P):
    out = {}
    for (k, a1, a2, j), v in P.items():
        if (a1 + a2) % 2 == 0 and (a1 + j) % 2 == 0:
            key = (k, a1, a2, j) if a1 <= a2 else (k, a2, a1, j)
            w = v if a1 == a2 else v * F(1, 2)
            nv = out.get(key, F(0)) + w
            if nv == 0:
                out.pop(key, None)
            else:
                out[key] = nv
    return out


def gen_mons(mw, me):
    return [(k, a, b, j) for k in range(mw // 2 + 1) for a in range(mw - 2 * k + 1)
            for b in range(mw - 2 * k - a + 1) for j in range(me + 1)]


def check_cholesky_nat(blk):
    check(isinstance(blk, dict), "block must be a JSON object")
    bname = blk.get("name", "<unnamed>")
    for req_b in ("m", "S", "D_G", "W", "R"):
        check(req_b in blk, f"missing required block field {req_b!r} in {bname}")
    if "margin" in blk:
        check_finite_num(blk["margin"], f"{bname}.margin")
    m = exact_int(blk["m"], f"{bname}.m")
    check(m > 0, f"non-positive block dim m={m} in {bname}")
    D_G = parse_int_entry(blk["D_G"], f"{bname}.D_G")
    S = parse_int_entry(blk["S"], f"{bname}.S")
    W_raw, R_raw = blk.get("W"), blk.get("R")
    check(isinstance(W_raw, list) and isinstance(R_raw, list) and len(W_raw) == m and len(R_raw) == m, f"W/R outer dim mismatch in {bname}")
    for i, r in enumerate(W_raw):
        check(isinstance(r, list) and len(r) == m, f"W row {i} length != {m} in {bname}")
    for i, r in enumerate(R_raw):
        check(isinstance(r, list) and len(r) == m, f"R row {i} length != {m} in {bname}")
    W = [[parse_int_entry(x, f"{bname}.W") for x in r] for r in W_raw]
    R = [[parse_int_entry(x, f"{bname}.R") for x in r] for r in R_raw]
    check(D_G > 0 and S > 0, f"non-positive D_G or S in {bname}")
    for i in range(m):
        for j in range(m):
            check(W[i][j] == W[j][i], "W not symmetric", "check failed: W[i][j] == W[j][i], \"W not symmetric\"")
    S2 = S * S
    E = [[S2 * W[i][j] - sum(R[k][i] * R[k][j] for k in range(m)) for j in range(m)] for i in range(m)]
    min_rat = F(10**18)
    for i in range(m):
        diag = E[i][i]
        off = sum(abs(E[i][j]) for j in range(m) if j != i)
        check(diag >= off and diag > 0, f"CholeskyNat failed on {blk['name']} row {i}: diag={diag}, off={off}", "check failed: diag >= off and diag > 0, f\"CholeskyNat failed on {blk['name']} row {i}: diag={diag}, off={off}\"")
        rat = F(diag - off, diag) if diag > 0 else F(0)
        if rat < min_rat:
            min_rat = rat
    return [[F(W[i][j], D_G) for j in range(m)] for i in range(m)], float(min_rat)


def azim_poly(m):
    cp = {(0, 0, 0, 1): F(1), (0, 1, 1, 0): F(-1)}
    rr = {(0, 0, 0, 0): F(1), (0, 2, 0, 0): F(-1), (0, 0, 2, 0): F(-1), (0, 2, 2, 0): F(1)}
    if m == 0:
        return {(0, 0, 0, 0): F(1)}
    if m == 1:
        return cp
    if m == 2:
        return pq_add({k: 2 * v for k, v in pq_mul(cp, cp).items()}, rr, F(-1))
    if m == 3:
        cp3 = pq_mul(cp, pq_mul(cp, cp))
        return pq_add({k: 4 * v for k, v in cp3.items()}, pq_mul(cp, rr), F(-3))
    if m == 4:
        cp2 = pq_mul(cp, cp)
        cp4 = pq_mul(cp2, cp2)
        t1 = {k: 8 * v for k, v in cp4.items()}
        t2 = pq_add(t1, pq_mul(cp2, rr), F(-8))
        return pq_add(t2, pq_mul(rr, rr), F(1))
    raise ValueError(m)


def laguerre2(p):
    return [F((-1) ** i * math.comb(p, i) * 2**i, math.factorial(i)) for i in range(p + 1)]


def exact_ft_poly(Q, a):
    """Exact Fourier transform Q_hat(w; u, v) in (s=||w||^2, p1=<w,u>, p2=<w,v>, eta=<u,v>)
    for f(x) = Q(||x||^2, <x,u>, <x,v>, <u,v>) exp(-a ||x||^2),
    divided by (sqrt(pi)/ra)^3 exp(-||w||^2) where w = pi/ra * xi.
    Uses exact differentiation in frequency space: x_j -> (i / (2 ra)) d/dw_j applied to exp(-||w||^2)!"""
    # Exact differential operators in frequency space: x_j <-> (i / (2 sqrt(a))) d/dw_j,
    # ||x||^2 <-> -(1/(4a)) Delta_w, acting on P(s, p1, p2, eta) * exp(-s).
    def d_ds(P):
        return {(k - 1, i1, i2, j): v * k for (k, i1, i2, j), v in P.items() if k > 0}

    def d_dp1(P):
        return {(k, i1 - 1, i2, j): v * i1 for (k, i1, i2, j), v in P.items() if i1 > 0}

    def d_dp2(P):
        return {(k, i1, i2 - 1, j): v * i2 for (k, i1, i2, j), v in P.items() if i2 > 0}

    def L_u(P):
        R = pq_add(d_ds(P), P, F(-1))
        out = pq_mul({(0, 1, 0, 0): F(2)}, R)
        out = pq_add(out, d_dp1(P))
        out = pq_add(out, pq_mul({(0, 0, 0, 1): F(1)}, d_dp2(P)))
        return out

    def L_v(P):
        R = pq_add(d_ds(P), P, F(-1))
        out = pq_mul({(0, 0, 1, 0): F(2)}, R)
        out = pq_add(out, pq_mul({(0, 0, 0, 1): F(1)}, d_dp1(P)))
        out = pq_add(out, d_dp2(P))
        return out

    def Lap(P):
        Ps = d_ds(P)
        Pss = d_ds(Ps)
        Pp1 = d_dp1(P)
        Pp2 = d_dp2(P)
        out = pq_mul({(1, 0, 0, 0): F(4)}, pq_add(pq_add(Pss, Ps, F(-2)), P))
        out = pq_add(out, pq_add(Ps, P, F(-1)), F(6))
        out = pq_add(out, pq_mul({(0, 1, 0, 0): F(4)}, pq_add(d_ds(Pp1), Pp1, F(-1))))
        out = pq_add(out, pq_mul({(0, 0, 1, 0): F(4)}, pq_add(d_ds(Pp2), Pp2, F(-1))))
        out = pq_add(out, d_dp1(Pp1))
        out = pq_add(out, d_dp2(Pp2))
        out = pq_add(out, pq_mul({(0, 0, 0, 1): F(2)}, d_dp2(Pp1)))
        return out

    # Note: (i / (2 sqrt(a)))^{i1 + i2} = (-1/(4a))^{(i1+i2)/2} since i1 + i2 is ALWAYS even!
    # So each pair of L_u/L_v multiplies by (-1/(4a)), and each Lap multiplies by (-1/(4a))!
    # Let's check for <x, u>^2: (-1/(4a)) L_u^2(1) = (-1/(4a)) (4 p1^2 - 2) = (1/(2a)) - p1^2 / a!
    # At w = 0: E[<x, u>^2] = 1/(2a). At w = w u (p1 = ||w||): int x_1^2 e^{-a x_1^2 - 2 i sqrt(a) w x_1}
    c_step = F(-1, 4) / a
    Q_hat = {}
    for (k, i1, i2, j), coeff in Q.items():
        check((i1 + i2) % 2 == 0, "check failed: (i1 + i2) % 2 == 0")
        P = {(0, 0, 0, j): coeff}
        for _ in range(i1):
            P = L_u(P)
        for _ in range(i2):
            P = L_v(P)
        for _ in range(k):
            P = Lap(P)
        sc = c_step ** (k + (i1 + i2) // 2)
        Q_hat = pq_add(Q_hat, P, sc)
    return Q_hat


def exact_iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def exact_iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def exact_iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def exact_iv_sqr(a):
    if a[0] >= 0:
        return (a[0] * a[0], a[1] * a[1])
    if a[1] <= 0:
        return (a[1] * a[1], a[0] * a[0])
    m = max(-a[0], a[1])
    return (F(0), m * m)


def exact_iv_pow(a, n):
    if n == 0:
        return (F(1), F(1))
    if n == 1:
        return a
    if n == 2:
        return exact_iv_sqr(a)
    r = exact_iv_sqr(exact_iv_pow(a, n // 2))
    return exact_iv_mul(r, a) if (n % 2) else r


def eval_Q_taylor_exact(T_orig, iv_s, iv_p1, iv_p2, iv_e):
    """Exact Fraction multivariate Taylor upper bound of Q on box (iv_s, iv_p1, iv_p2, iv_e)."""
    COMB = [[math.comb(k, j) for j in range(6)] for k in range(6)]
    sc = (iv_s[0] + iv_s[1]) / 2
    p1c = (iv_p1[0] + iv_p1[1]) / 2
    p2c = (iv_p2[0] + iv_p2[1]) / 2
    ec = (iv_e[0] + iv_e[1]) / 2
    rs = (iv_s[1] - iv_s[0]) / 2
    rp1 = (iv_p1[1] - iv_p1[0]) / 2
    rp2 = (iv_p2[1] - iv_p2[0]) / 2
    re = (iv_e[1] - iv_e[0]) / 2

    def make_shift(c, deg):
        cp = [F(1)] * (deg + 1)
        for p in range(1, deg + 1):
            cp[p] = cp[p - 1] * c
        return [[F(COMB[k][j]) * cp[k - j] if j <= k else F(0) for k in range(deg + 1)] for j in range(deg + 1)]

    Ms = make_shift(sc, 5)
    M1 = make_shift(p1c, 4)
    M2 = make_shift(p2c, 4)
    Me = make_shift(ec, 4)

    A4 = {}
    for (k, i, j, l), val in T_orig.items():
        if not val:
            continue
        for a in range(k + 1):
            va = val * Ms[a][k]
            if not va:
                continue
            for ii in range(i + 1):
                vi = va * M1[ii][i]
                if not vi:
                    continue
                for jj in range(j + 1):
                    vj = vi * M2[jj][j]
                    if not vj:
                        continue
                    for ll in range(l + 1):
                        vl = vj * Me[ll][l]
                        if vl:
                            key = (a, ii, jj, ll)
                            A4[key] = A4.get(key, F(0)) + vl

    ws = [rs ** k for k in range(6)]
    w1 = [rp1 ** k for k in range(5)]
    w2 = [rp2 ** k for k in range(5)]
    we = [re ** k for k in range(5)]
    tot = A4.get((0, 0, 0, 0), F(0))
    for (a, i, j, l), v in A4.items():
        if a == 0 and i == 0 and j == 0 and l == 0:
            continue
        if (a % 2 == 0) and (i % 2 == 0) and (j % 2 == 0) and (l % 2 == 0) and v <= 0:
            continue
        tot += abs(v) * ws[a] * w1[i] * w2[j] * we[l]
    return tot


def audit_cert(cert_json, qrat_txt, btree_path, expected_tag=None, expected_btree_sha256=None, n_spot=600):
    d = load_json_no_dups(cert_json)
    check(isinstance(d, dict), "certificate root must be a JSON object")
    for req in ("tag", "h", "L", "D", "r_a", "a", "R2", "R0_dyadic", "TMAX_num256",
                "p0_exact", "total_sos_blocks", "shell_stats", "basis", "c_mono_q", "charts"):
        check(req in d, f"missing required certificate field {req!r}")
    L, D = exact_int(d["L"], "L"), exact_int(d["D"], "D")
    check(L == 2 and D == 5, f"unexpected truncation parameters L={L}, D={D}")
    if expected_tag is not None:
        check(d.get("tag") == expected_tag, f"cert json tag {d.get('tag')} != expected {expected_tag}")
    hq = parse_rat_str(d["h"], "h")
    ra = parse_rat_str(d["r_a"], "r_a")
    a  = parse_rat_str(d["a"], "a")
    R2 = parse_rat_str(d["R2"], "R2")
    r0_raw = d["R0_dyadic"]
    check_finite_num(r0_raw, "R0_dyadic")
    r0_json = F(r0_raw)
    check(r0_json.denominator in (1, 2, 4, 8, 16) and r0_json > 0, f"R0_dyadic must be a positive 1/16 dyadic, got {r0_raw!r}")
    tmax_json = exact_int(d["TMAX_num256"], "TMAX_num256")
    tot_blk_json = exact_int(d["total_sos_blocks"], "total_sos_blocks")
    check(hq > 0 and ra > 0 and a > 0, f"non-positive h={hq}, ra={ra}, or a={a}")
    check(a == ra * ra and R2 == F(1) + hq * hq, "check failed: a == ra * ra and R2 == F(1) + hq * hq")
    check(r0_json * r0_json >= R2, f"R0_dyadic^2 < R2: {r0_json}^2 < {R2}")
    check(tmax_json == 107, f"TMAX_num256 must equal 107, got {tmax_json}")
    check(tot_blk_json == 31, f"total_sos_blocks must equal 31, got {tot_blk_json}")
    for diag_k in ("bound_float", "gap_closure_pct", "t_slack", "min_dd_margin"):
        if diag_k in d:
            check_finite_num(d[diag_k], diag_k)
    if "max_den_bits" in d:
        check(exact_int(d["max_den_bits"], "max_den_bits") > 0, "max_den_bits must be positive")
    raw_basis = d["basis"]
    check(isinstance(raw_basis, list) and len(raw_basis) == 62, "basis must be a list of length 62")
    basis = []
    for bi, row in enumerate(raw_basis):
        check(isinstance(row, list) and len(row) == 4, f"basis[{bi}] must be a 4-element list")
        k, i1, i2, j = [exact_int(v, f"basis[{bi}][{c}]") for c, v in enumerate(row)]
        check(0 <= k <= D and 0 <= i1 <= 2 * L and 0 <= i2 <= 2 * L and 0 <= j <= 2 * L,
              f"basis[{bi}] exponent out of range: {(k, i1, i2, j)}")
        basis.append((k, i1, i2, j))
    raw_cq = d["c_mono_q"]
    check(isinstance(raw_cq, list) and len(raw_cq) == len(basis), "c_mono_q length mismatch")
    c_q = [parse_rat_str(x, f"c_mono_q[{ci}]") for ci, x in enumerate(raw_cq)]

    # 1. Verify qrat_txt matches cert_json bit-for-bit in Fraction!
    with open(qrat_txt) as fq:
        hdr = fq.readline().split()
        check(F(hdr[0]) == hq and F(hdr[1]) == R2 and int(hdr[2]) == len(basis), "check failed: F(hdr[0]) == hq and F(hdr[1]) == R2 and int(hdr[2]) == len(basis)")
        for idx, (k, i1, i2, j) in enumerate(basis):
            p = fq.readline().split()
            check((int(p[0]), int(p[1]), int(p[2]), int(p[3])) == (k, i1, i2, j), "check failed: (int(p[0]), int(p[1]), int(p[2]), int(p[3])) == (k, i1, i2, j)")
            check(F(p[4]) == c_q[idx], f"qrat mismatch at term {idx}", "check failed: F(p[4]) == c_q[idx], f\"qrat mismatch at term {idx}\"")
        check(fq.read().strip() == "", "check failed: fq.read().strip() == \"\"")

    # Build Q as exact sym polynomial in (s, p1, p2, eta)
    Q = {}
    for (k, i1, i2, j), c in zip(basis, c_q):
        for key in ((k, i1, i2, j), (k, i2, i1, j)):
            Q[key] = Q.get(key, F(0)) + c / 2
    p0_q = sum(v for (k, i1, i2, j), v in Q.items() if k == 0 and i1 == 0 and i2 == 0)
    check(p0_q == parse_rat_str(d["p0_exact"], "p0_exact") and p0_q > 0, "p0_exact mismatch or non-positive")

    # 2. Independent exact Fourier transform Q_hat and polar representation
    Q_hat = exact_ft_poly(Q, a)
    # Polar substitution: s = t, p1 = sqrt(t) z1, p2 = sqrt(t) z2 -> exponent of t is k + (i1 + i2)//2
    Q_hat_polar = {}
    for (k, i1, i2, j), v in Q_hat.items():
        check((i1 + i2) % 2 == 0, "check failed: (i1 + i2) % 2 == 0")
        key = (k + (i1 + i2) // 2, i1, i2, j)
        Q_hat_polar[key] = Q_hat_polar.get(key, F(0)) + v

    # Reconstruct Fourier RHS from ALL 10 CholeskyNat blocks (m = 0..4, eps in {0, 1})
    F_rhs = {}
    min_dd = 1e99
    n_blks = 0
    for m in range(2 * L + 1):
        az = azim_poly(m)
        blks = d["charts"][f"Fourier_m{m}"]
        check(len(blks) == 2, "check failed: len(blks) == 2")
        for eps, blk in enumerate(blks):
            exp_fname = f"F_m{m}_G{eps}"
            check(isinstance(blk, dict) and blk.get("name") == exp_fname,
                  f"Fourier_m{m}[{eps}] name mismatch: got {blk.get('name')!r}, expected {exp_fname!r}")
            G_q, dd = check_cholesky_nat(blk)
            min_dd = min(min_dd, dd)
            n_blks += 1
            deg = (D - eps) // 2
            # Basis in (t, z1) and (t, z2): L_p(2t) * PT_{l, m}(z)
            b_left, b_right = [], []
            for l in range((m + 1) // 2, L + 1):
                for p in range(deg + 1):
                    pl, pr = {}, {}
                    for ti, lv in enumerate(laguerre2(p)):
                        if not lv:
                            continue
                        for zi, pv in enumerate(PT[(l, m)]):
                            if pv:
                                pl[(ti, zi, 0, 0)] = pl.get((ti, zi, 0, 0), F(0)) + lv * pv
                                pr[(ti, 0, zi, 0)] = pr.get((ti, 0, zi, 0), F(0)) + lv * pv
                    b_left.append(pl)
                    b_right.append(pr)
            dim = len(b_left)
            check(len(G_q) == dim, "check failed: len(G_q) == dim")
            mul_g = pq_mul({(eps, 0, 0, 0): F(2 if eps else 1)}, az)
            for r in range(dim):
                for c in range(dim):
                    gv = G_q[r][c]
                    if gv:
                        term = pq_mul(mul_g, pq_mul(b_left[r], b_right[c]))
                        F_rhs = pq_add(F_rhs, term, gv)
    check(F_rhs == Q_hat_polar, "Fourier PSD exact-Q identity FAILED!", "check failed: F_rhs == Q_hat_polar, \"Fourier PSD exact-Q identity FAILED!\"")

    # Verify positive semidefiniteness of the frequency-zero kernel Q_hat(0; u, v) - 1 via nonnegative Legendre coefficients.
    q_dc = {j: v for (k, i1, i2, j), v in Q_hat.items() if k == 0 and i1 == 0 and i2 == 0}
    check(all(j % 2 == 0 and j <= 2 * L for j in q_dc), "check failed: all(j % 2 == 0 and j <= 2 * L for j in q_dc)")
    rem = [q_dc.get(j, F(0)) for j in range(2 * L + 1)]
    rem[0] -= 1
    for l in range(L, -1, -1):
        P = [F(0)] * (2 * l + 1)
        for k in range(l + 1):
            P[2 * l - 2 * k] = F((-1) ** k * math.comb(2 * l, k) * math.comb(4 * l - 2 * k, 2 * l), 2 ** (2 * l))
        c_l = rem[2 * l] / P[2 * l]
        check(c_l >= 0, f"DC Legendre coeff l={l} negative: {c_l}", "check failed: c_l >= 0, f\"DC Legendre coeff l={l} negative: {c_l}\"")
        for j, x in enumerate(P):
            rem[j] -= c_l * x
    check(all(x == 0 for x in rem), "check failed: all(x == 0 for x in rem)")

    # 4. Verify Far-Field Putinar SOS exact-Q identity (21 blocks, s = u + R2)
    U_PLUS_R2 = {(1, 0, 0, 0): F(1), (0, 0, 0, 0): R2}
    S_p = [pq_pow(U_PLUS_R2, k) for k in range(D + 1)]
    FF_lhs = {}
    for (k, i1, i2, j), v in Q.items():
        FF_lhs = pq_add(FF_lhs, pq_mul(S_p[k], {(0, i1, i2, j): -v}))
    FF_lhs = sym_d4(FF_lhs)

    ONE = {(0, 0, 0, 0): F(1)}
    U_GEN = {(1, 0, 0, 0): F(1)}
    G_E = {(0, 0, 0, 0): F(1), (0, 0, 0, 2): F(-1)}
    G_GRAM = {(1, 0, 0, 0): F(1), (1, 0, 0, 2): F(-1), (0, 0, 0, 0): R2, (0, 0, 0, 2): -R2,
              (0, 2, 0, 0): F(-1), (0, 0, 2, 0): F(-1), (0, 1, 1, 1): F(2)}
    G_S1 = {(1, 0, 0, 0): F(1), (0, 0, 0, 0): R2, (0, 2, 0, 0): F(-1)}
    g_map = {"1": (ONE, 0, 0), "u": (U_GEN, 2, 0), "ge": (G_E, 0, 2), "gram": (G_GRAM, 2, 2), "s1": (G_S1, 2, 0)}

    ff_bases = {}
    for gname in ("1", "u", "ge", "gram"):
        gp, gw, ge = g_map[gname]
        mons = gen_mons((2 * D - gw) // 2, (2 * L - ge) // 2)
        for cu in (0, 1):
            sp, sm = [], []
            for m_t in mons:
                if (m_t[1] + m_t[2]) % 2 == 0 and (m_t[1] + m_t[3]) % 2 == cu:
                    if m_t[1] == m_t[2]:
                        sp.append({m_t: F(1)})
                    elif m_t[1] < m_t[2]:
                        m2 = (m_t[0], m_t[2], m_t[1], m_t[3])
                        sp.append({m_t: F(1), m2: F(1)})
                        sm.append({m_t: F(1), m2: F(-1)})
            if sp:
                ff_bases[f"FF_{gname}_u{cu}_p"] = (gp, sp)
            if sm:
                ff_bases[f"FF_{gname}_u{cu}_m"] = (gp, sm)
        b2d = [{m_t: F(1)} for m_t in mons if (m_t[1] + m_t[2]) % 2 == 1 and (m_t[1] + m_t[3]) % 2 == 0]
        if b2d:
            ff_bases[f"FF_{gname}_2d"] = (gp, b2d)
    mons_s1 = gen_mons((2 * D - 2) // 2, (2 * L) // 2)
    ff_bases["FF_s1_p00"] = (G_S1, [{m_t: F(1)} for m_t in mons_s1 if (m_t[1] + m_t[2]) % 2 == 0 and (m_t[1] + m_t[3]) % 2 == 0])

    FF_rhs = {}
    check(isinstance(d["charts"], dict) and set(d["charts"].keys()) == {"Fourier_m0", "Fourier_m1", "Fourier_m2", "Fourier_m3", "Fourier_m4", "FarField"}, "unexpected chart key set")
    ff_names = [b.get("name") for b in d["charts"]["FarField"]]
    check(len(ff_names) == len(ff_bases) and set(ff_names) == set(ff_bases.keys()), "FarField block-name set mismatch")
    for blk in d["charts"]["FarField"]:
        G_q, dd = check_cholesky_nat(blk)
        min_dd = min(min_dd, dd)
        n_blks += 1
        gp, bvecs = ff_bases[blk["name"]]
        dim = len(bvecs)
        check(len(G_q) == dim, "check failed: len(G_q) == dim")
        for r in range(dim):
            for c in range(r, dim):
                gv = G_q[r][c]
                if gv:
                    mult = F(1) if r == c else F(2)
                    prod = sym_d4(pq_mul(gp, pq_mul(bvecs[r], bvecs[c])))
                    FF_rhs = pq_add(FF_rhs, prod, mult * gv)
    check(FF_rhs == FF_lhs, "Far-Field Putinar SOS exact-Q identity FAILED!", "check failed: FF_rhs == FF_lhs, \"Far-Field Putinar SOS exact-Q identity FAILED!\"")

    # 5. Exact numerical bound U / 10^9
    num = hq * (ra ** 3) * p0_q / 4
    U = math.isqrt(math.floor(num * num * 10**18 / PI_LOWER))
    while num * num * 10**18 > U * U * PI_LOWER:
        U += 1
    check(d["tag"] in EXPECTED_SUITE and U == EXPECTED_SUITE[d["tag"]][1], f"computed U={U} != expected published U")

    # 6. Full structural parse of shell_<tag>.btree (SHA-256 verified against certs/shell_btree_raw.sha256) + stratified exact-Fraction leaf spot-audit
    if btree_path.endswith(".gz"):
        with gzip.open(btree_path, "rb") as fb:
            raw = fb.read()
    else:
        with open(btree_path, "rb") as fb:
            raw = fb.read()
    check(expected_btree_sha256 is not None, f"missing expected raw btree SHA-256 entry for {d['tag']}")
    got_sha = hashlib.sha256(raw).hexdigest()
    check(got_sha == expected_btree_sha256, f"raw btree SHA-256 mismatch for {d['tag']}: {got_sha} != {expected_btree_sha256}")
    check(raw[:8] == b"CYL3BT01", "check failed: raw[:8] == b\"CYL3BT01\"")
    r0_16, tm_256, nb = struct.unpack("<IIQ", raw[8:24])
    check(nb == len(raw) - 24, "check failed: nb == len(raw) - 24")
    check(tm_256 < 256 and tm_256 * tm_256 + 512 * tm_256 >= 65536, "check failed: tm_256 < 256 and tm_256 * tm_256 + 512 * tm_256 >= 65536")
    R0 = F(r0_16, 16)
    TM = F(tm_256, 256)
    check(R0 * R0 >= R2, "check failed: R0 * R0 >= R2")
    check(R0 == r0_json, f"btree R0 ({R0}) != cert JSON R0_dyadic ({r0_json})")
    check(tm_256 == tmax_json, f"btree tm_256 ({tm_256}) != cert JSON TMAX_num256 ({tmax_json})")
    body = raw[24:]

    rng = random.Random(20261224)
    by_op = {0x10: [], 0x11: [], 0x12: [], 0x13: [], 0x14: [], 0x15: []}
    counts = {k: 0 for k in by_op}
    splits = 0
    ptr = 0

    stack = [(F(0), R0, F(0), R0, F(0), R0, F(0), TM)]
    while stack:
        x10, x11, x20, x21, x30, x31, t0, t1 = stack.pop()
        op = body[ptr]
        ptr += 1
        if op <= 3:
            splits += 1
            if op == 0:
                m = (x10 + x11) / 2
                stack.append((m, x11, x20, x21, x30, x31, t0, t1))
                stack.append((x10, m, x20, x21, x30, x31, t0, t1))
            elif op == 1:
                m = (x20 + x21) / 2
                stack.append((x10, x11, m, x21, x30, x31, t0, t1))
                stack.append((x10, x11, x20, m, x30, x31, t0, t1))
            elif op == 2:
                m = (x30 + x31) / 2
                stack.append((x10, x11, x20, x21, m, x31, t0, t1))
                stack.append((x10, x11, x20, x21, x30, m, t0, t1))
            else:
                m = (t0 + t1) / 2
                stack.append((x10, x11, x20, x21, x30, x31, m, t1))
                stack.append((x10, x11, x20, x21, x30, x31, t0, m))
        else:
            extra = None
            if op == 0x15:
                extra = struct.unpack("<hhh", body[ptr:ptr + 6])
                ptr += 6
            check(op in counts, f"Unknown opcode {op}", "check failed: op in counts, f\"Unknown opcode {op}\"")
            counts[op] += 1
            # Reservoir sample up to n_spot // 6 per opcode
            cap = max(100, n_spot // 6)
            buf = by_op[op]
            if len(buf) < cap:
                buf.append(((x10, x11), (x20, x21), (x30, x31), (t0, t1), extra))
            else:
                j_r = rng.randrange(counts[op])
                if j_r < cap:
                    buf[j_r] = ((x10, x11), (x20, x21), (x30, x31), (t0, t1), extra)
    check(ptr == nb, f"Unconsumed bytes: {ptr} != {nb}", "check failed: ptr == nb, f\"Unconsumed bytes: {ptr} != {nb}\"")

    # Verify every sampled leaf in EXACT Fraction interval arithmetic!
    smin = min(F(1), hq * hq)
    hh = hq / 2
    spot_ok = 0
    for op, samples in by_op.items():
        for (x1, x2, x3, t, extra) in samples:
            t0, t1 = t
            c_lo = (1 - t1 * t1) / (1 + t1 * t1)
            c_hi = (1 - t0 * t0) / (1 + t0 * t0)
            s_lo = (2 * t0) / (1 + t0 * t0)
            s_hi = (2 * t1) / (1 + t1 * t1)
            ct = (c_lo, c_hi)
            st = (s_lo, s_hi)
            eta = (max(F(-1), c_lo * c_lo - s_hi * s_hi), min(F(1), c_hi * c_hi - s_lo * s_lo))
            s_iv = exact_iv_add(exact_iv_add(exact_iv_sqr(x1), exact_iv_sqr(x2)), exact_iv_sqr(x3))
            p1_iv = exact_iv_add(exact_iv_mul(x1, st), exact_iv_mul(x3, ct))
            p2_iv = exact_iv_sub(exact_iv_mul(x3, ct), exact_iv_mul(x1, st))
            if op == 0x10:
                check(s_iv[0] >= R2, "check failed: s_iv[0] >= R2")
            elif op == 0x11:
                check(s_iv[1] < smin, "check failed: s_iv[1] < smin")
            elif op in (0x12, 0x13):
                q_hi = eval_Q_taylor_exact(Q, s_iv, p1_iv, p2_iv, eta)
                check(q_hi <= 0, f"Exact Fraction Q_hi={float(q_hi)} > 0 on op={hex(op)}", "check failed: q_hi <= 0, f\"Exact Fraction Q_hi={float(q_hi)} > 0 on op={hex(op)}\"")
            elif op in (0x14, 0x15):
                d1, d2, d3 = (F(0), F(0), F(0)) if op == 0x14 else (F(extra[0], 256), F(extra[1], 256), F(extra[2], 256))
                hx1, hx2, hx3 = (x1[0] / 2, x1[1] / 2), (x2[0] / 2, x2[1] / 2), (x3[0] / 2, x3[1] / 2)
                w1 = (hx1[0] + d1, hx1[1] + d1)
                w2 = (hx2[0] + d2, hx2[1] + d2)
                w3 = (hx3[0] + d3, hx3[1] + d3)
                u1 = (d1 - hx1[1], d1 - hx1[0])
                u2 = (d2 - hx2[1], d2 - hx2[0])
                u3 = (d3 - hx3[1], d3 - hx3[0])
                wv = exact_iv_sub(exact_iv_mul(w3, ct), exact_iv_mul(w1, st))
                wxu = exact_iv_add(exact_iv_mul(u1, st), exact_iv_mul(u3, ct))
                rv = exact_iv_add(exact_iv_sqr(exact_iv_add(exact_iv_mul(w1, ct), exact_iv_mul(w3, st))), exact_iv_sqr(w2))
                ru = exact_iv_add(exact_iv_sqr(exact_iv_sub(exact_iv_mul(u1, ct), exact_iv_mul(u3, st))), exact_iv_sqr(u2))
                check(max(abs(wv[0]), abs(wv[1])) < hh, "check failed: max(abs(wv[0]), abs(wv[1])) < hh")
                check(max(abs(wxu[0]), abs(wxu[1])) < hh, "check failed: max(abs(wxu[0]), abs(wxu[1])) < hh")
                check(rv[1] < F(1, 4) and ru[1] < F(1, 4), "check failed: rv[1] < F(1, 4) and ru[1] < F(1, 4)")
            spot_ok += 1

    tot_leaves = sum(counts.values())
    check(tot_leaves == splits + 1, "check failed: tot_leaves == splits + 1")
    check("shell_stats" in d, "missing required shell_stats in cert JSON")
    if True:
        ss = d["shell_stats"]
        check(isinstance(ss, dict), "shell_stats must be a JSON object")
        check(exact_int(ss["total_leaves"], "shell_stats.total_leaves") == tot_leaves, "shell_stats.total_leaves mismatch")
        check(exact_int(ss["stuck"], "shell_stats.stuck") == 0, "shell_stats.stuck != 0")
        check(exact_int(ss["far"], "shell_stats.far") == counts[0x10], "shell_stats.far mismatch")
        check(exact_int(ss["near"], "shell_stats.near") == counts[0x11], "shell_stats.near mismatch")
        check(exact_int(ss["q_fast"], "shell_stats.q_fast") == counts[0x12], "shell_stats.q_fast mismatch")
        check(exact_int(ss["q_taylor"], "shell_stats.q_taylor") == counts[0x13], "shell_stats.q_taylor mismatch")
        check(exact_int(ss["ov_mid"], "shell_stats.ov_mid") == counts[0x14], "shell_stats.ov_mid mismatch")
        check(exact_int(ss["ov_shift"], "shell_stats.ov_shift") == counts[0x15], "shell_stats.ov_shift mismatch")
        check(exact_int(ss["btree_bytes"], "shell_stats.btree_bytes") == len(raw) - 24, "shell_stats.btree_bytes mismatch")
    print(f"  [PASS] h={hq} ({d['tag']}): U={U}/10^9 | {n_blks}/31 CholeskyNat OK (min_dd={min_dd:.4f}) | "
          f"Fourier+DC+FarField zero nonzero residuals | btree {tot_leaves} leaves parsed | {spot_ok}/{spot_ok} sampled leaves rechecked in exact Fraction")
    print(f"    raw_btree_sha256={got_sha} expected_raw_btree_sha256={expected_btree_sha256}")


if __name__ == "__main__":
    _here = os.path.dirname(os.path.abspath(__file__))
    wdir = _here if os.path.isdir(os.path.join(_here, "certs")) else os.path.dirname(_here)
    argv = sys.argv[1:]
    btree_dir = None
    if "--btree-dir" in argv:
        idx = argv.index("--btree-dir")
        check(idx + 1 < len(argv), "missing value for --btree-dir")
        btree_dir = os.path.abspath(argv[idx + 1])
        argv = argv[:idx] + argv[idx + 2:]
    tags = argv if argv else list(EXPECTED_SUITE.keys())
    check(len(tags) > 0, "no certificate tags specified")
    for tag in tags:
        check(tag in EXPECTED_SUITE, f"unknown certificate tag: {tag}")
    raw_sha_map = {}
    raw_sha_file = os.path.join(wdir, "certs", "shell_btree_raw.sha256")
    check(os.path.isfile(raw_sha_file), f"missing required raw btree hash manifest: {raw_sha_file}")
    if True:
        for ln in open(raw_sha_file):
            parts = ln.strip().split()
            if len(parts) == 2:
                raw_sha_map[parts[1]] = parts[0]
    challenge_lean = os.path.join(wdir, "lean_repo", "Challenge.lean")
    defs_lean = os.path.join(wdir, "lean_repo", "CongruentCylinders", "Defs.lean")
    print("=== INDEPENDENT ZERO-DEPENDENCY PURE-PYTHON EXACT-Q AUDITOR ===")
    print(f"  btree_mode: {'decompressed-dir' if btree_dir is not None else 'compressed-certs'}")
    ch_sha = sha256_file(challenge_lean)
    df_sha = sha256_file(defs_lean)
    print(f"  Challenge.lean sha256: {ch_sha}")
    print(f"  Defs.lean      sha256: {df_sha}")
    audited = 0
    for tag in tags:
        exp_h, exp_U = EXPECTED_SUITE[tag]
        cj = os.path.join(wdir, "certs", f"cert_{tag}_L2D5.json")
        qr = os.path.join(wdir, "certs", f"qrat_{tag}.txt")
        bt = os.path.join(btree_dir, f"shell_{tag}.btree") if btree_dir is not None else os.path.join(wdir, "certs", f"shell_{tag}.btree.gz")
        check(os.path.isfile(cj), f"missing cert json: {cj}")
        check(os.path.isfile(qr), f"missing qrat file: {qr}")
        check(os.path.isfile(bt), f"missing btree file: {bt}")
        n_ch = verify_lean_qrat_link(challenge_lean, tag, exp_h, exp_U, qr)
        n_df = verify_lean_qrat_link(defs_lean, tag, exp_h, exp_U, qr)
        check(n_ch == 62 and n_df == 62, f"expected 62 monomials for {tag}, got {n_ch}/{n_df}")
        exp_bt_sha = raw_sha_map.get(f"shell_{tag}.btree")
        print(f"  [{tag}] cert_sha256={sha256_file(cj)} qrat_sha256={sha256_file(qr)} btree_src_sha256={sha256_file(bt)}")
        print(f"    canonical Challenge.lean==Defs.lean==qrat (62/62 terms, U={exp_U}/10^9) OK")
        audit_cert(cj, qr, bt, expected_tag=tag, expected_btree_sha256=exp_bt_sha)
        audited += 1
    check(audited == len(tags) and audited > 0, "not all requested tags were audited")
    check(ch_sha == EXPECTED_CHALLENGE_SHA256,
          f"Challenge.lean SHA-256 mismatch: {ch_sha} != {EXPECTED_CHALLENGE_SHA256}")
    check(df_sha == EXPECTED_DEFS_SHA256,
          f"Defs.lean SHA-256 mismatch: {df_sha} != {EXPECTED_DEFS_SHA256}")
    print(f"INDEPENDENT_EXACT_Q_AUDIT=PASS ({audited}/{audited} certificates verified; canonical Lean<->qrat & pinned Challenge/Defs SHA-256 100% matched)")
