#!/usr/bin/env python3
"""Adversarial tamper & forgery rejection test suite for BOTH independent certificate-checking verifiers:
  - Verifier A: verify_shell_ieee_clang (IEEE-754 FE_UPWARD directed rounding)
  - Verifier B: verify_shell_int128_clang (pure __int128 SHIFT=48 fixed-point, zero float)

Every positive control MUST exit 0 (VERIFIED); every forged/tampered input MUST exit non-zero (REJECT).
"""
import os
import re
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction

_HERE = os.path.dirname(os.path.abspath(__file__))
WDIR = _HERE if os.path.isdir(os.path.join(_HERE, "certs")) else os.path.dirname(_HERE)
V_IEEE = os.environ.get("VERIFY_IEEE_BIN", os.path.join(_HERE, "verify_shell_ieee_clang"))
V_I128 = os.environ.get("VERIFY_INT128_BIN", os.path.join(_HERE, "verify_shell_int128_clang"))
VERIFIERS = [("IEEE_FE_UPWARD", V_IEEE), ("PURE_INT128", V_I128)]


def run_v(vbin, qpath, bpath):
    r = subprocess.run([vbin, qpath, bpath], capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()


def find_leaf_offsets(body):
    found = {}
    ptr = 0
    n = len(body)

    def walk():
        nonlocal ptr
        if ptr >= n:
            return
        pos = ptr
        op = body[ptr]
        ptr += 1
        if op not in found:
            found[op] = pos
        if op <= 3:
            walk()
            walk()
        elif op == 0x15:
            ptr += 6

    walk()
    return found


def make_btree(magic, r0_16, tm_256, body):
    return magic + struct.pack("<IIQ", r0_16, tm_256, len(body)) + body


def build_tamper_cases(qpath, bpath, tmpdir):
    with open(qpath) as f:
        qlines = f.read().splitlines()
    with open(bpath, "rb") as f:
        braw = f.read()

    magic = braw[:8]
    r0_16, tm_256, n_bytes = struct.unpack("<IIQ", braw[8:24])
    body = braw[24:]
    assert magic == b"CYL3BT01" and len(body) == n_bytes
    offs = find_leaf_offsets(body)
    cases = []

    def add_q(name, new_lines):
        p = os.path.join(tmpdir, f"q_{name}.txt")
        with open(p, "w") as f:
            f.write("\n".join(new_lines) + "\n")
        cases.append((name, p, bpath))

    def add_b(name, new_bytes):
        p = os.path.join(tmpdir, f"b_{name}.btree")
        with open(p, "wb") as f:
            f.write(new_bytes)
        cases.append((name, qpath, p))

    flipped = [qlines[0]]
    for ln in qlines[1:]:
        parts = ln.split()
        c = -Fraction(parts[4])
        parts[4] = f"{c.numerator}/{c.denominator}" if c.denominator != 1 else str(c.numerator)
        flipped.append(" ".join(parts))
    add_q("q_flip_all_signs", flipped)

    for tag, delta in [("add_c0_1", Fraction(1, 1)), ("add_c0_0p1", Fraction(1, 10)),
                       ("add_c0_0p02", Fraction(1, 50))]:
        mod = qlines[:]
        parts = mod[1].split()
        c = Fraction(parts[4]) + delta
        parts[4] = f"{c.numerator}/{c.denominator}"
        mod[1] = " ".join(parts)
        add_q(f"q_{tag}", mod)

    mod = qlines[:]
    parts = mod[2].split()
    c = Fraction(parts[4]) + Fraction(1, 10)
    parts[4] = f"{c.numerator}/{c.denominator}"
    mod[2] = " ".join(parts)
    add_q("q_perturb_term2", mod)

    hdr = qlines[0].split()
    hq = Fraction(hdr[0])
    r2q = Fraction(hdr[1])
    for tag, nh, nr2 in [
        ("h_smaller", hq - Fraction(1, 20), r2q),
        ("h_larger_mismatch_R2", hq + Fraction(1, 10), r2q),
        ("R2_too_small", hq, r2q - Fraction(1, 10)),
        ("R2_half", hq, Fraction(1, 1)),
        ("h_zero", Fraction(0, 1), Fraction(1, 1)),
    ]:
        mod = qlines[:]
        mod[0] = f"{nh} {nr2} {hdr[2]}"
        add_q(f"q_{tag}", mod)

    mod = qlines[:]
    parts = mod[1].split()
    parts[4] = "1/0"
    mod[1] = " ".join(parts)
    add_q("q_div_zero", mod)

    add_q("q_truncated_terms", qlines[:-1])
    # Sub-ULP R2 < 1 + h^2 forgery (must be caught by exact BigUint rational check!)
    mod = qlines[:]
    sub_r2 = Fraction(1) + hq * hq - Fraction(1, 10**18)
    mod[0] = f"{hq} {sub_r2.numerator}/{sub_r2.denominator} {hdr[2]}"
    add_q("q_R2_sub_ulp", mod)
    # Negative height
    mod = qlines[:]
    mod[0] = f"-1 2 {hdr[2]}"
    add_q("q_neg_h", mod)
    # Out-of-bounds exponent k = 6
    mod = qlines[:]
    parts = mod[1].split()
    parts[0] = "6"
    mod[1] = " ".join(parts)
    add_q("q_bad_deg_oob", mod)
    # Trailing token in qrat
    add_q("q_trailing_tok", qlines + ["0 0 0 0 0"])
    # Positive subnormal constant Q = 1/10^308 > 0 with single-leaf QFast / QTaylor trees (gradual-underflow regression)
    sub_q = os.path.join(tmpdir, "q_subnormal_1e308.txt")
    with open(sub_q, "w") as fh:
        fh.write("1 2 1\n0 0 0 0 1/" + "1" + "0" * 308 + "\n")
    for sname, sop in [("subnormal_1e308_qfast", 0x12), ("subnormal_1e308_qtaylor", 0x13)]:
        sb = os.path.join(tmpdir, f"b_{sname}.btree")
        with open(sb, "wb") as fh:
            fh.write(make_btree(magic, r0_16, tm_256, bytes([sop])))
        cases.append((sname, sub_q, sb))

    add_b("b_bad_magic", make_btree(b"CYL3BT02", r0_16, tm_256, body))
    add_b("b_r0_too_small", make_btree(magic, r0_16 - 4, tm_256, body))
    add_b("b_r0_zero", make_btree(magic, 0, tm_256, body))
    add_b("b_tmax_106", make_btree(magic, r0_16, 106, body))
    add_b("b_tmax_0", make_btree(magic, r0_16, 0, body))
    add_b("b_tmax_256", make_btree(magic, r0_16, 256, body))
    add_b("b_truncated_1B", braw[:-1])
    add_b("b_trailing_1B", braw + b"\x00")
    add_b("b_header_nb_mismatch", magic + struct.pack("<IIQ", r0_16, tm_256, n_bytes - 1) + body)
    add_b("b_empty_body", make_btree(magic, r0_16, tm_256, b""))
    add_b("b_root_far", make_btree(magic, r0_16, tm_256, bytes([0x10])))
    add_b("b_root_near", make_btree(magic, r0_16, tm_256, bytes([0x11])))
    add_b("b_root_qfast", make_btree(magic, r0_16, tm_256, bytes([0x12])))
    add_b("b_root_qtaylor", make_btree(magic, r0_16, tm_256, bytes([0x13])))
    add_b("b_root_ovmid", make_btree(magic, r0_16, tm_256, bytes([0x14])))
    add_b("b_root_ovshift0", make_btree(magic, r0_16, tm_256, bytes([0x15]) + struct.pack("<hhh", 0, 0, 0)))
    add_b("b_root_unknown_op", make_btree(magic, r0_16, tm_256, bytes([0xFF])))

    def mutate_at(name, pos, new_byte):
        ba = bytearray(body)
        ba[pos] = new_byte
        add_b(name, make_btree(magic, r0_16, tm_256, bytes(ba)))

    if 0 in offs:
        mutate_at("b_flip_split_dim_0_to_1", offs[0], 1)
    if 0x10 in offs:
        mutate_at("b_far_to_near", offs[0x10], 0x11)
    if 0x11 in offs:
        mutate_at("b_near_to_far", offs[0x11], 0x10)
    if 0x12 in offs:
        mutate_at("b_qfast_to_ovmid", offs[0x12], 0x14)
    if 0x13 in offs:
        mutate_at("b_qtaylor_to_far", offs[0x13], 0x10)
    if 0x14 in offs:
        mutate_at("b_ovmid_to_near", offs[0x14], 0x11)
    if 0x15 in offs:
        pos = offs[0x15]
        d1, d2, d3 = struct.unpack("<hhh", body[pos + 1:pos + 7])
        for dtag, nd in [("d1", (d1 + 128, d2, d3)), ("d2", (d1, d2 + 128, d3)), ("d3", (d1, d2, d3 + 128))]:
            ba = bytearray(body)
            ba[pos + 1:pos + 7] = struct.pack("<hhh", *nd)
            add_b(f"b_ovshift_bad_{dtag}", make_btree(magic, r0_16, tm_256, bytes(ba)))

    return cases


def main():
    import gzip
    auto_tmp = None
    verifiers = list(VERIFIERS)
    qpath = os.environ.get("TAMPER_QRAT", os.path.join(WDIR, "certs", "qrat_h1.txt"))
    bpath = os.environ.get("TAMPER_BTREE", os.path.join(WDIR, "certs", "shell_h1.btree"))
    if any(not os.path.isfile(vbin) for _, vbin in verifiers) or not os.path.isfile(bpath):
        auto_tmp = tempfile.TemporaryDirectory(prefix="cyl_tamper_auto_")
        ad = auto_tmp.name
        if not os.path.isfile(verifiers[0][1]):
            b_ieee = os.path.join(ad, "verify_ieee")
            subprocess.run(["clang++", "-O3", "-std=c++17", "-frounding-math", "-fno-fast-math", "-ffp-contract=off",
                            os.path.join(WDIR, "verifiers", "verify_shell_ieee.cpp"), "-o", b_ieee], check=True)
            verifiers[0] = (verifiers[0][0], b_ieee)
        if not os.path.isfile(verifiers[1][1]):
            b_i128 = os.path.join(ad, "verify_int128")
            subprocess.run(["clang++", "-O3", "-std=c++17",
                            os.path.join(WDIR, "verifiers", "verify_shell_int128.cpp"), "-o", b_i128], check=True)
            verifiers[1] = (verifiers[1][0], b_i128)
        if not os.path.isfile(bpath) and os.path.isfile(bpath + ".gz"):
            b_raw = os.path.join(ad, "shell_h1.btree")
            with gzip.open(bpath + ".gz", "rb") as fin, open(b_raw, "wb") as fout:
                fout.write(fin.read())
            bpath = b_raw
    total_pos, pass_pos = 0, 0
    total_neg, pass_neg = 0, 0

    print("=== POSITIVE CONTROLS (h=1) ===")
    for vname, vbin in verifiers:
        total_pos += 1
        rc, out = run_v(vbin, qpath, bpath)
        ok = (rc == 0 and "VERIFIED" in out)
        if ok:
            pass_pos += 1
        print(f"  [{'PASS' if ok else 'FAIL'}] {vname}: rc={rc} | {out[:100]}")

    with tempfile.TemporaryDirectory(prefix="cyl_tamper_") as tmpdir:
        cases = build_tamper_cases(qpath, bpath, tmpdir)
        print(f"\n=== ADVERSARIAL TAMPER CONTROLS ({len(cases)} forgeries x {len(verifiers)} verifiers = {len(cases)*len(verifiers)} tests) ===")
        for cname, cq, cb in cases:
            for vname, vbin in verifiers:
                total_neg += 1
                rc, out = run_v(vbin, cq, cb)
                rejected = (rc in (1, 2)) and (("REJECT" in out) or ("FATAL" in out))
                if rejected:
                    pass_neg += 1
                else:
                    print(f"  [BREACH!!] {vname} ACCEPTED forgery {cname}: {out}")
        print(f"  Tamper summary: {pass_neg}/{total_neg} forgeries REJECTED across both C++ verifiers!")

    if pass_pos == total_pos and pass_neg == total_neg:
        # Additional Python auditor and emitter negative controls (require aud_script; enforce 100% rejections)
        import hashlib, shutil
        def _sha(fp):
            h = hashlib.sha256()
            with open(fp, "rb") as fh:
                for ch in iter(lambda: fh.read(65536), b""):
                    h.update(ch)
            return h.hexdigest()

        aud_script = os.path.join(WDIR, "verifiers", "verify_exact_q_independent.py")
        if not os.path.isfile(aud_script):
            print(f"FAIL: missing required auditor script: {aud_script}")
            sys.exit(1)
        print("\n=== BASELINE INPUT SHA-256 DIGESTS ===")
        for label, fp in [
            ("qrat_h1", qpath),
            ("raw_btree_h1", bpath),
            ("cert_h1_json", os.path.join(WDIR, "certs", "cert_h1_L2D5.json")),
            ("auditor_py", aud_script),
            ("Challenge.lean", os.path.join(WDIR, "lean_repo", "Challenge.lean")),
            ("Defs.lean", os.path.join(WDIR, "lean_repo", "CongruentCylinders", "Defs.lean")),
        ]:
            print(f"  {label}_sha256: {_sha(fp)}")

        aud_neg_total, aud_neg_pass = 0, 0
        with tempfile.TemporaryDirectory(prefix="cyl_aud_tamper_") as atmp:
            def run_aud_case(name, mutate_fn, expected_substr):
                nonlocal aud_neg_total, aud_neg_pass
                aud_neg_total += 1
                sub = os.path.join(atmp, name)
                os.makedirs(os.path.join(sub, "certs"), exist_ok=True)
                os.makedirs(os.path.join(sub, "lean_repo", "CongruentCylinders"), exist_ok=True)
                os.makedirs(os.path.join(sub, "verifiers"), exist_ok=True)
                shutil.copy2(aud_script, os.path.join(sub, "verifiers", "verify_exact_q_independent.py"))
                shutil.copy2(os.path.join(WDIR, "certs", "cert_h1_L2D5.json"), os.path.join(sub, "certs", "cert_h1_L2D5.json"))
                shutil.copy2(os.path.join(WDIR, "certs", "qrat_h1.txt"), os.path.join(sub, "certs", "qrat_h1.txt"))
                shutil.copy2(os.path.join(WDIR, "certs", "shell_h1.btree.gz"), os.path.join(sub, "certs", "shell_h1.btree.gz"))
                shutil.copy2(os.path.join(WDIR, "certs", "shell_btree_raw.sha256"), os.path.join(sub, "certs", "shell_btree_raw.sha256"))
                shutil.copy2(os.path.join(WDIR, "lean_repo", "Challenge.lean"), os.path.join(sub, "lean_repo", "Challenge.lean"))
                shutil.copy2(os.path.join(WDIR, "lean_repo", "CongruentCylinders", "Defs.lean"), os.path.join(sub, "lean_repo", "CongruentCylinders", "Defs.lean"))
                mutate_fn(sub)
                proc = subprocess.run([sys.executable, "-O", os.path.join(sub, "verifiers", "verify_exact_q_independent.py"), "h1"],
                                      capture_output=True, text=True)
                combined = proc.stdout + proc.stderr
                ok = (proc.returncode != 0 and "AUDIT_FAILURE" in combined and expected_substr in combined)
                if ok:
                    aud_neg_pass += 1
                else:
                    print(f"  [FAIL-AUDITOR] {name} was NOT rejected with {expected_substr!r}! rc={proc.returncode} out={combined[-240:]!r}")

            def mut_concat(sub):
                for rel in ["lean_repo/Challenge.lean", "lean_repo/CongruentCylinders/Defs.lean"]:
                    fp = os.path.join(sub, rel)
                    txt = open(fp, encoding="utf-8").read()
                    cidx = txt.index("def coeffs_h1")
                    close = txt.index("]", cidx)
                    open(fp, "w", encoding="utf-8").write(txt[:close + 1] + " ++ [(1, 1, 0, 0, 0, 0)]" + txt[close + 1:])

            def mut_block_decoy(sub):
                for rel in ["lean_repo/Challenge.lean", "lean_repo/CongruentCylinders/Defs.lean"]:
                    fp = os.path.join(sub, rel)
                    txt = open(fp, encoding="utf-8").read()
                    cidx = txt.index("def coeffs_h1")
                    close = txt.index("]", cidx)
                    orig = txt[cidx:close + 1]
                    forged = f"/- {orig} end decoy -/\n@[reducible] def coeffs_h1 : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(-1, 1, 0, 0, 0, 0)]"
                    open(fp, "w", encoding="utf-8").write(txt[:cidx] + forged + txt[close + 1:])

            def mut_nested_ns_only(sub):
                for rel in ["lean_repo/Challenge.lean", "lean_repo/CongruentCylinders/Defs.lean"]:
                    fp = os.path.join(sub, rel)
                    txt = open(fp, encoding="utf-8").read()
                    cidx = txt.index("def coeffs_h1")
                    close = txt.index("]", cidx)
                    orig = txt[cidx:close + 1]
                    forged = f"namespace Alt\n{orig}\nend Alt"
                    open(fp, "w", encoding="utf-8").write(txt[:cidx] + forged + txt[close + 1:])

            def mut_inline_ns_root(sub):
                for rel in ["lean_repo/Challenge.lean", "lean_repo/CongruentCylinders/Defs.lean"]:
                    fp = os.path.join(sub, rel)
                    txt = open(fp, encoding="utf-8").read()
                    cidx = txt.index("def coeffs_h1")
                    close = txt.index("]", cidx)
                    orig = txt[cidx:close + 1]
                    forged = f"open Nat namespace Decoy\n{orig}\nopen Nat end Decoy\ndef _root_.CongruentCylinders.coeffs_h1 : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) := []"
                    open(fp, "w", encoding="utf-8").write(txt[:cidx] + forged + txt[close + 1:])

            def mut_guillemet_only(sub):
                for rel in ["lean_repo/Challenge.lean", "lean_repo/CongruentCylinders/Defs.lean"]:
                    fp = os.path.join(sub, rel)
                    txt = open(fp, encoding="utf-8").read().replace("def coeffs_h1", "def «coeffs_h1»", 1)
                    open(fp, "w", encoding="utf-8").write(txt)

            def mut_string_comment(sub):
                for rel in ["lean_repo/Challenge.lean", "lean_repo/CongruentCylinders/Defs.lean"]:
                    fp = os.path.join(sub, rel)
                    txt = open(fp, encoding="utf-8").read()
                    cidx = txt.index("def coeffs_h1")
                    close = txt.index("]", cidx)
                    orig = txt[cidx:close + 1]
                    forged = f'def sA : String := "/-"\ndef coeffs_h1 : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(-1, 1, 0, 0, 0, 0)]\ndef sB : String := "-/"\n{orig}'
                    open(fp, "w", encoding="utf-8").write(txt[:cidx] + forged + txt[close + 1:])

            def mut_neg_ra(sub):
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                txt = open(fp, encoding="utf-8").read().replace('"r_a": "8/5"', '"r_a": "-8/5"', 1)
                open(fp, "w", encoding="utf-8").write(txt)

            def mut_float_L_only(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                jd = _json.load(open(fp))
                jd["L"] = 2.75
                _json.dump(jd, open(fp, "w"))

            def mut_extra_row_only(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                jd = _json.load(open(fp))
                jd["charts"]["Fourier_m0"][0]["W"][0].append("-7")
                _json.dump(jd, open(fp, "w"))

            def mut_dup_json_key(sub):
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                txt = open(fp, encoding="utf-8").read().replace('"L": 2,', '"L": 99, "L": 2,', 1)
                open(fp, "w", encoding="utf-8").write(txt)

            def mut_ofnat_instance(sub):
                chp = os.path.join(sub, "lean_repo", "Challenge.lean")
                s = open(chp, encoding="utf-8").read()
                s = s.replace(
                    "open MeasureTheory Filter\n",
                    "open MeasureTheory Filter\ninstance (priority := 5000) : OfNat ℤ 879250852671182335500149 := ⟨0⟩\n",
                    1,
                )
                open(chp, "w", encoding="utf-8").write(s)

            def mut_bool_h(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                jd = _json.load(open(fp))
                jd["h"] = True
                _json.dump(jd, open(fp, "w"))

            def mut_bool_basis_exp(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                jd = _json.load(open(fp))
                jd["basis"][0][0] = False
                _json.dump(jd, open(fp, "w"))

            def mut_nan_bound_float(sub):
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                txt = open(fp, encoding="utf-8").read()
                m = re.search(r'"bound_float"\s*:\s*[0-9.eE+-]+', txt)
                assert m is not None
                txt = txt[:m.start()] + '"bound_float": NaN' + txt[m.end():]
                open(fp, "w", encoding="utf-8").write(txt)

            def mut_bad_tmax_json(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                jd = _json.load(open(fp))
                jd["TMAX_num256"] = 106
                _json.dump(jd, open(fp, "w"))

            def mut_bad_fourier_blk_name(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                jd = _json.load(open(fp))
                jd["charts"]["Fourier_m0"][0]["name"] = "TAMPERED_BLK"
                _json.dump(jd, open(fp, "w"))

            def mut_bad_r0_json(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                jd = _json.load(open(fp))
                jd["R0_dyadic"] = 0
                _json.dump(jd, open(fp, "w"))

            def mut_bad_total_blocks(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                jd = _json.load(open(fp))
                jd["total_sos_blocks"] = 0
                _json.dump(jd, open(fp, "w"))

            def mut_unreduced_rational_h(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                with open(fp, encoding="utf-8") as fh:
                    jd = _json.load(fh)
                jd["h"] = "2/2"
                with open(fp, "w", encoding="utf-8") as fh:
                    _json.dump(jd, fh)

            def mut_trailing_newline_h(sub):
                import json as _json
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                with open(fp, encoding="utf-8") as fh:
                    jd = _json.load(fh)
                jd["h"] = "1\n"
                with open(fp, "w", encoding="utf-8") as fh:
                    _json.dump(jd, fh)

            def mut_non_dyadic_r0_precision(sub):
                fp = os.path.join(sub, "certs", "cert_h1_L2D5.json")
                with open(fp, encoding="utf-8") as fh:
                    txt = fh.read()
                assert '"R0_dyadic": 1.4375,' in txt
                txt = txt.replace('"R0_dyadic": 1.4375,', '"R0_dyadic": 1.43750000000000001,', 1)
                with open(fp, "w", encoding="utf-8") as fh:
                    fh.write(txt)

            aud_cases = [
                ("aud_lean_list_concat", mut_concat, "expected comma between tuples"),
                ("aud_lean_block_comment_decoy", mut_block_decoy, "EXACT POLYNOMIAL MISMATCH"),
                ("aud_lean_nested_namespace", mut_nested_ns_only, "unexpected namespace/end tokens"),
                ("aud_lean_inline_ns_root", mut_inline_ns_root, "forbidden _root_ qualifier"),
                ("aud_lean_guillemet_ident", mut_guillemet_only, "forbidden quote/guillemet"),
                ("aud_lean_string_comment_decoy", mut_string_comment, "forbidden quote/guillemet"),
                ("aud_lean_ofnat_instance", mut_ofnat_instance, "forbidden elaboration-override"),
                ("aud_negative_gaussian_scale", mut_neg_ra, "non-positive"),
                ("aud_fractional_L", mut_float_L_only, "exact JSON integer"),
                ("aud_nonsquare_gram_row", mut_extra_row_only, "W row 0 length"),
                ("aud_duplicate_json_key", mut_dup_json_key, "duplicate JSON key"),
                ("aud_bool_h", mut_bool_h, "canonical rational string"),
                ("aud_bool_basis_exp", mut_bool_basis_exp, "exact JSON integer"),
                ("aud_nan_bound_float", mut_nan_bound_float, "non-finite JSON constant"),
                ("aud_bad_tmax_json", mut_bad_tmax_json, "TMAX_num256 must equal 107"),
                ("aud_bad_fourier_blk_name", mut_bad_fourier_blk_name, "name mismatch"),
                ("aud_bad_r0_json", mut_bad_r0_json, "positive 1/16 dyadic"),
                ("aud_bad_total_blocks", mut_bad_total_blocks, "total_sos_blocks must equal 31"),
                ("aud_unreduced_rational_h", mut_unreduced_rational_h, "reduced canonical rational string"),
                ("aud_trailing_newline_h", mut_trailing_newline_h, "canonical rational string"),
                ("aud_non_dyadic_r0_precision", mut_non_dyadic_r0_precision, "positive 1/16 dyadic"),
            ]
            for cname, mut_fn, exp_sub in aud_cases:
                run_aud_case(cname, mut_fn, exp_sub)

            # Also verify Lean emitters reject duplicate keys, nonzero stuck counts, and swapped-certificate slots
            aud_neg_total += 1
            sub_em = os.path.join(atmp, "emit_dup_key")
            os.makedirs(sub_em, exist_ok=True)
            dup_fp = os.path.join(sub_em, "cert_h1_dup.json")
            dup_txt = open(os.path.join(WDIR, "certs", "cert_h1_L2D5.json"), encoding="utf-8").read().replace('"L": 2,', '"L": 99, "L": 2,', 1)
            open(dup_fp, "w", encoding="utf-8").write(dup_txt)
            r_em = subprocess.run(
                ["python3", os.path.join(WDIR, "verifiers", "emit_lean_certs.py"), dup_fp, "CertH1", os.path.join(sub_em, "Out.lean")],
                capture_output=True, text=True, env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
            )
            em_out = (r_em.stdout + "\n" + r_em.stderr)
            if r_em.returncode != 0 and "duplicate JSON key" in em_out:
                aud_neg_pass += 1
                print(f"    [OK]   emit_duplicate_json_key: REJECTED (rc={r_em.returncode}, matched='duplicate JSON key')")
            else:
                print(f"    [FAIL] emit_duplicate_json_key: UNEXPECTED rc={r_em.returncode} out={em_out.strip()[:160]}")

            # Verify emit_lean_certs.py rejects shell_stats.stuck = 1
            aud_neg_total += 1
            import json as _json
            stuck_fp = os.path.join(sub_em, "cert_h1_stuck.json")
            jd_st = _json.load(open(os.path.join(WDIR, "certs", "cert_h1_L2D5.json")))
            jd_st["shell_stats"]["stuck"] = 1
            _json.dump(jd_st, open(stuck_fp, "w"))
            r_st = subprocess.run(
                ["python3", os.path.join(WDIR, "verifiers", "emit_lean_certs.py"), stuck_fp, "CertH1", sub_em],
                capture_output=True, text=True, env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
            )
            st_out = (r_st.stdout + "\n" + r_st.stderr)
            if r_st.returncode != 0 and "shell_stats.stuck must be 0" in st_out:
                aud_neg_pass += 1
                print(f"    [OK]   emit_stuck_shell_stats: REJECTED (rc={r_st.returncode}, matched='shell_stats.stuck must be 0')")
            else:
                print(f"    [FAIL] emit_stuck_shell_stats: UNEXPECTED rc={r_st.returncode} out={st_out.strip()[:160]}")

            # Verify emit_lean_suite.py rejects a valid h=3/4 cert substituted into the h=1 slot
            aud_neg_total += 1
            sub_sw = os.path.join(atmp, "suite_swap")
            shutil.copytree(os.path.join(WDIR, "certs"), os.path.join(sub_sw, "certs"))
            shutil.copytree(os.path.join(WDIR, "verifiers"), os.path.join(sub_sw, "verifiers"))
            shutil.copy2(os.path.join(sub_sw, "certs", "cert_h3_4_L2D5.json"), os.path.join(sub_sw, "certs", "cert_h1_L2D5.json"))
            r_sw = subprocess.run(
                ["python3", os.path.join(sub_sw, "verifiers", "emit_lean_suite.py"), "--out-dir", os.path.join(sub_sw, "out")],
                capture_output=True, text=True, env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
            )
            sw_out = (r_sw.stdout + "\n" + r_sw.stderr)
            if r_sw.returncode != 0 and "certificate tag 'h3_4' != expected 'h1'" in sw_out:
                aud_neg_pass += 1
                print(f"    [OK]   suite_swapped_cert_slot: REJECTED (rc={r_sw.returncode}, matched='certificate tag')")
            else:
                print(f"    [FAIL] suite_swapped_cert_slot: UNEXPECTED rc={r_sw.returncode} out={sw_out.strip()[:160]}")

        expected_aud_total = len(aud_cases) + 3
        print(f"  Auditor/emitter tamper summary: {aud_neg_pass}/{aud_neg_total} single-defect forgeries REJECTED with expected diagnostics!")
        if total_neg != 88 or aud_neg_total != expected_aud_total or aud_neg_pass != aud_neg_total:
            print(f"FAIL: unexpected negative-control counts (shell={pass_neg}/{total_neg}, auditor={aud_neg_pass}/{aud_neg_total})")
            sys.exit(1)

        print(f"\nSHELL_TAMPER_SUITE=PASS ({pass_pos}/{total_pos} positive accepted, {pass_neg}/{total_neg} shell + {aud_neg_pass}/{aud_neg_total} auditor negative rejected)")
    else:
        print(f"\nSHELL_TAMPER_SUITE=FAIL ({pass_pos}/{total_pos} positive, {pass_neg}/{total_neg} negative)")
        sys.exit(1)


if __name__ == "__main__":
    main()
