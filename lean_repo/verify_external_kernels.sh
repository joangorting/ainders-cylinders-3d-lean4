#!/usr/bin/env bash
# Path-neutral replay of the clean Lean 4 project build, isolated Init-only QratRef
# definitional equality proofs (for both Solution and isolated Challenge), and external
# kernels (leanexport, comparator, nanoda_bin, con-ron).
# External tools (`lean`, `leanexport`, `nanoda_bin`, `con-ron`) reside in the Lean v4.36.0 toolchain `bin/` directory.
set -euo pipefail

LDIR="$(cd "$(dirname "$0")" && pwd -P)"
RDIR="$(cd "$LDIR/.." && pwd -P)"
OUT_DIR="${1:-$(mktemp -d /tmp/cyl_ext_kernels.XXXXXX)}"
mkdir -p "$OUT_DIR"
OUT_DIR="$(cd "$OUT_DIR" && pwd -P)"
cd "$LDIR"

VERIFY_EXPORTS_SHA256="${VERIFY_EXPORTS_SHA256:-1}"
ALLOW_STANDALONE_SKIP="${ALLOW_STANDALONE_SKIP:-0}"
if [ "$VERIFY_EXPORTS_SHA256" != "0" ] && [ "$VERIFY_EXPORTS_SHA256" != "1" ]; then
  echo "ERROR: VERIFY_EXPORTS_SHA256 must be 0 or 1 (got '$VERIFY_EXPORTS_SHA256')" >&2
  exit 2
fi
if [ "$ALLOW_STANDALONE_SKIP" != "0" ] && [ "$ALLOW_STANDALONE_SKIP" != "1" ]; then
  echo "ERROR: ALLOW_STANDALONE_SKIP must be 0 or 1 (got '$ALLOW_STANDALONE_SKIP')" >&2
  exit 2
fi

LEAN_BIN="$(lake env which lean)"
TC_BIN="$(dirname "$LEAN_BIN")"
LEANEXPORT="$TC_BIN/leanexport"
NANODA="$TC_BIN/nanoda_bin"
CONRON="$TC_BIN/con-ron"
for tool in "$LEAN_BIN" "$LEANEXPORT" "$NANODA" "$CONRON"; do
  if [ ! -x "$tool" ]; then
    echo "ERROR: required toolchain binary not found: $tool" >&2
    exit 2
  fi
done

SKIPPED_ANY=0
if [ "$VERIFY_EXPORTS_SHA256" = "0" ]; then
  echo "SKIPPED: VERIFY_EXPORTS_SHA256=0 requested (partial replay)"
  SKIPPED_ANY=1
fi

echo "=== 0a. Cleaning project build artifacts and rebuilding CongruentCylinders Solution with --wfail ==="
rm -rf .lake/build/lib/lean/CongruentCylinders .lake/build/lib/lean/CongruentCylinders.* \
       .lake/build/lib/lean/Solution.* \
       .lake/build/ir/CongruentCylinders .lake/build/ir/CongruentCylinders.* \
       .lake/build/ir/Solution.*
lake --wfail build CongruentCylinders Solution

echo "=== 0b. Compiling isolated Init-only QratRef.lean and Solution Lean rfl linkage proofs ==="
if [ ! -d "$RDIR/certs" ]; then
  if [ "$ALLOW_STANDALONE_SKIP" = "1" ]; then
    echo "SKIPPED: ../certs not found"
    SKIPPED_ANY=1
  else
    echo "ERROR: required ../certs directory not found (set ALLOW_STANDALONE_SKIP=1 for partial replay)" >&2
    exit 1
  fi
else
  python3 - "$RDIR/certs" "$OUT_DIR/QratRef.lean" "$OUT_DIR/QratLinkSolution.lean" "$OUT_DIR/QratLinkChallenge_body.txt" << 'PY'
import os, re, sys
from fractions import Fraction as F

def need(cond, msg):
    if not cond:
        raise RuntimeError("QRAT_LINK_ERROR: " + msg)

RAT_RE = re.compile(r"^-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?$")
SUITE = [
    ("h3_4",   "CertH3_4",   F(3, 4)),
    ("h9_10",  "CertH9_10",  F(9, 10)),
    ("h1",     "CertH1",     F(1, 1)),
    ("h11_10", "CertH11_10", F(11, 10)),
    ("h5_4",   "CertH5_4",   F(5, 4)),
]
cdir, ref_out, sol_out, ch_body_out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
ref_lines = [
    "-- Pure Init-only reference numerals elaborated in complete isolation from project and Mathlib environments.\n",
    "namespace QratRef\n",
]
sol_lines = [
    "import QratRef\n",
    "import CongruentCylinders.Defs\n",
    "import CongruentCylinders.CertH3_4\n",
    "import CongruentCylinders.CertH9_10\n",
    "import CongruentCylinders.CertH1\n",
    "import CongruentCylinders.CertH11_10\n",
    "import CongruentCylinders.CertH5_4\n",
    "namespace QratLinkSolution\n",
]
ch_lines = []
for tag, mod, exp_h in SUITE:
    qpath = os.path.join(cdir, f"qrat_{tag}.txt")
    need(os.path.isfile(qpath), f"missing {qpath}")
    qlines = [ln.strip() for ln in open(qpath) if ln.strip()]
    need(len(qlines) >= 2, f"truncated qrat {qpath}")
    hdr = qlines[0].split()
    need(len(hdr) == 3, f"header must have 3 fields in {qpath}")
    h_s, r2_s, nt_s = hdr
    need(RAT_RE.match(h_s) and RAT_RE.match(r2_s) and nt_s.isdigit(), f"non-canonical header in {qpath}")
    hq, r2q, n = F(h_s), F(r2_s), int(nt_s)
    need(hq > 0 and hq == exp_h, f"height mismatch in {qpath}: {hq} != {exp_h}")
    need(r2q == F(1) + hq * hq, f"R2 mismatch in {qpath}: {r2q} != 1 + h^2")
    need(n == 62 and len(qlines) == 1 + n, f"expected 62 terms in {qpath}, got header={n} lines={len(qlines)-1}")
    items = []
    for ln in qlines[1:]:
        parts = ln.split()
        need(len(parts) == 5, f"bad term line in {qpath}: {ln}")
        for idx_p in range(4):
            need(parts[idx_p].isdigit(), f"non-integer exponent in {qpath}")
        k, i1, i2, j = int(parts[0]), int(parts[1]), int(parts[2]), int(parts[3])
        need(0 <= k <= 5 and 0 <= i1 <= 4 and 0 <= i2 <= 4 and 0 <= j <= 4, f"exponent out of range in {qpath}")
        need(RAT_RE.match(parts[4]), f"non-canonical rational coeff in {qpath}")
        fr = F(parts[4])
        items.append(f"({fr.numerator}, {fr.denominator}, {k}, {i1}, {i2}, {j})")
    lst = "[" + ", ".join(items) + "]"
    ref_lines.append(f"def coeffs_{tag} : List (Int × Nat × Nat × Nat × Nat × Nat) := {lst}\n")
    ref_lines.append(f"def hn_{tag} : Nat := {hq.numerator}\n")
    ref_lines.append(f"def hd_{tag} : Nat := {hq.denominator}\n")
    ref_lines.append(f"def r2n_{tag} : Nat := {r2q.numerator}\n")
    ref_lines.append(f"def r2d_{tag} : Nat := {r2q.denominator}\n")
    sol_lines.append(f"example : CongruentCylinders.coeffs_{tag} = QratRef.coeffs_{tag} := rfl\n")
    sol_lines.append(
        f"example : CongruentCylinders.{mod}.cert.hn * QratRef.hd_{tag} = QratRef.hn_{tag} * CongruentCylinders.{mod}.cert.hd := rfl\n"
    )
    sol_lines.append(
        f"example : QratRef.r2n_{tag} * (CongruentCylinders.{mod}.cert.hd * CongruentCylinders.{mod}.cert.hd) = "
        f"(CongruentCylinders.{mod}.cert.hd * CongruentCylinders.{mod}.cert.hd + CongruentCylinders.{mod}.cert.hn * CongruentCylinders.{mod}.cert.hn) * QratRef.r2d_{tag} := rfl\n"
    )
    ch_lines.append(f"example : CongruentCylinders.coeffs_{tag} = QratRef.coeffs_{tag} := rfl\n")
ref_lines.append("end QratRef\n")
sol_lines.append("end QratLinkSolution\n")
open(ref_out, "w").writelines(ref_lines)
open(sol_out, "w").writelines(sol_lines)
open(ch_body_out, "w").writelines(ch_lines)
PY
  # Step 1: compile QratRef.lean in COMPLETE isolation (Init only — NO project or Mathlib .oleans on LEAN_PATH!)
  LEAN_PATH="$OUT_DIR" "$LEAN_BIN" --root="$OUT_DIR" -o "$OUT_DIR/QratRef.olean" "$OUT_DIR/QratRef.lean"
  echo "LEAN_QRATREF_INIT_ONLY=PASS (isolated Init-only reference numerals compiled)"
  # Step 2: prove Solution matches QratRef by rfl
  FULL_LEAN_PATH="$(lake env printenv LEAN_PATH)"
  LEAN_PATH="$FULL_LEAN_PATH:$OUT_DIR" "$LEAN_BIN" --root="$OUT_DIR" "$OUT_DIR/QratLinkSolution.lean"
  echo "LEAN_SOLUTION_QRAT_RFL_LINKAGE=PASS (5/5 coeffs + height + R2 exact rfl proofs against Init-only QratRef compiled)"
fi

echo "=== 0c. Recording pre-replay project artifact SHA-256 digests (.olean / .olean.private / .olean.server) ==="
find .lake/build/lib/lean -name "*.olean" | sort | xargs shasum -a 256 > "$OUT_DIR/oleans_pre.sha256"
find .lake/build/lib/lean \( -name "*.olean" -o -name "*.olean.private" -o -name "*.olean.server" \) | sort | xargs shasum -a 256 > "$OUT_DIR/artifacts_pre.sha256"

echo "=== 1. Isolated Challenge.lean compile (Mathlib-only LEAN_PATH, excluding project .oleans) ==="
MATHLIB_PATH="$(lake env printenv LEAN_PATH | tr ':' '\n' | grep -v "$LDIR/.lake/build/lib/lean" | paste -sd ':' -)"
CH_ALIAS="CanonicalChallenge$(shasum -a 256 Challenge.lean | cut -c1-16)"
mkdir -p "$OUT_DIR/$CH_ALIAS"
cp Challenge.lean "$OUT_DIR/$CH_ALIAS/Challenge.lean"
LEAN_PATH="$MATHLIB_PATH:$OUT_DIR" "$LEAN_BIN" --root="$OUT_DIR" -o "$OUT_DIR/$CH_ALIAS/Challenge.olean" "$OUT_DIR/$CH_ALIAS/Challenge.lean"

if [ -f "$OUT_DIR/QratLinkChallenge_body.txt" ]; then
  {
    echo "import QratRef"
    echo "import $CH_ALIAS.Challenge"
    echo "namespace QratLinkChallenge"
    cat "$OUT_DIR/QratLinkChallenge_body.txt"
    echo "end QratLinkChallenge"
  } > "$OUT_DIR/QratLinkChallenge.lean"
  LEAN_PATH="$MATHLIB_PATH:$OUT_DIR" "$LEAN_BIN" --root="$OUT_DIR" "$OUT_DIR/QratLinkChallenge.lean"
  echo "LEAN_CHALLENGE_QRAT_RFL_LINKAGE=PASS (5/5 isolated Challenge coeffs exact rfl proofs against Init-only QratRef compiled)"
fi

echo "=== 2. Validating 38-name leanexport_targets.txt and exporting challenge.ndjson / solution.ndjson ==="
TARGETS=()
while IFS= read -r line; do
  line="${line// /}"
  [ -n "$line" ] && TARGETS+=("$line")
done < leanexport_targets.txt
if [ "${#TARGETS[@]}" -ne 38 ]; then
  echo "ERROR: expected 38 targets in leanexport_targets.txt, found ${#TARGETS[@]}" >&2
  exit 1
fi
PATH="$TC_BIN:$PATH" LEAN_PATH="$MATHLIB_PATH:$OUT_DIR" "$LEANEXPORT" "$CH_ALIAS.Challenge" -- "${TARGETS[@]}" > "$OUT_DIR/challenge.ndjson"
lake env "$LEANEXPORT" Solution -- "${TARGETS[@]}" > "$OUT_DIR/solution.ndjson"

CH_SRC_SHA="$(shasum -a 256 Challenge.lean | awk '{print $1}')"
CH_EXP_SHA="$(shasum -a 256 "$OUT_DIR/challenge.ndjson" | awk '{print $1}')"
SOL_EXP_SHA="$(shasum -a 256 "$OUT_DIR/solution.ndjson" | awk '{print $1}')"
{
  echo "Challenge.lean: $CH_SRC_SHA"
  echo "challenge.ndjson: $CH_EXP_SHA ($(stat -f%z "$OUT_DIR/challenge.ndjson" 2>/dev/null || stat -c%s "$OUT_DIR/challenge.ndjson") bytes)"
  echo "solution.ndjson: $SOL_EXP_SHA ($(stat -f%z "$OUT_DIR/solution.ndjson" 2>/dev/null || stat -c%s "$OUT_DIR/solution.ndjson") bytes)"
} | tee "$OUT_DIR/exports_replay.sha256"

if [ "$VERIFY_EXPORTS_SHA256" = "1" ]; then
  if [ ! -f "$RDIR/receipts/exports.sha256" ]; then
    if [ "$ALLOW_STANDALONE_SKIP" = "1" ]; then
      echo "SKIPPED: ../receipts/exports.sha256 not found"
      SKIPPED_ANY=1
    else
      echo "ERROR: required ../receipts/exports.sha256 not found" >&2
      exit 1
    fi
  else
    EXP_CH_SRC="$(awk '$2=="lean_repo/Challenge.lean"{print $1}' "$RDIR/receipts/exports.sha256")"
    EXP_CH_ND="$(awk '$2=="challenge.ndjson"{print $1}' "$RDIR/receipts/exports.sha256")"
    EXP_SOL_ND="$(awk '$2=="solution.ndjson"{print $1}' "$RDIR/receipts/exports.sha256")"
    if [ "$CH_SRC_SHA" != "$EXP_CH_SRC" ] || [ "$CH_EXP_SHA" != "$EXP_CH_ND" ] || [ "$SOL_EXP_SHA" != "$EXP_SOL_ND" ]; then
      echo "ERROR: regenerated export hashes do not match receipts/exports.sha256" >&2
      exit 1
    fi
    echo "EXPORTS_SHA256_MATCH=PASS (Challenge.lean, challenge.ndjson, solution.ndjson verified against receipts/exports.sha256)"
  fi
fi

echo "=== 3. Running lake comparator (non-sandboxed on macOS, Lean default kernel) ==="
python3 - "$LDIR/comparator.json" "$CH_ALIAS.Challenge" "$OUT_DIR/comparator_run.json" << 'PY'
import json, sys
cfg = json.load(open(sys.argv[1]))
cfg["challenge_module"] = sys.argv[2]
cfg.pop("enable_nanoda", None)
cfg.setdefault("external_kernels", {})
json.dump(cfg, open(sys.argv[3], "w"), indent=2)
PY
lake comparator --config "$OUT_DIR/comparator_run.json" --challenge-from-export "$OUT_DIR/challenge.ndjson" --solution-from-export "$OUT_DIR/solution.ndjson" --inadvisably-no-sandbox 2>&1 | tee "$OUT_DIR/comparator.log"

echo "=== 4. Running independent Rust kernel nanoda_bin ==="
python3 - "$LDIR/nanoda_config.json" "$OUT_DIR/solution.ndjson" "$OUT_DIR/nanoda_run.json" << 'PY'
import json, sys
cfg = json.load(open(sys.argv[1]))
cfg["export_file_path"] = sys.argv[2]
json.dump(cfg, open(sys.argv[3], "w"), indent=2)
PY
"$NANODA" "$OUT_DIR/nanoda_run.json" 2>&1 | tee "$OUT_DIR/nanoda.log"

echo "=== 5. Running independent Rust kernel con-ron --verified --jobs=2 ==="
"$CONRON" --verified --jobs=2 "$OUT_DIR/solution.ndjson" 2>&1 | tee "$OUT_DIR/conron.log"

echo "=== 6. Verifying full project artifact invariance (.olean / .olean.private / .olean.server) ==="
find .lake/build/lib/lean -name "*.olean" | sort | xargs shasum -a 256 > "$OUT_DIR/oleans_post.sha256"
find .lake/build/lib/lean \( -name "*.olean" -o -name "*.olean.private" -o -name "*.olean.server" \) | sort | xargs shasum -a 256 > "$OUT_DIR/artifacts_post.sha256"
diff -u "$OUT_DIR/oleans_pre.sha256" "$OUT_DIR/oleans_post.sha256"
diff -u "$OUT_DIR/artifacts_pre.sha256" "$OUT_DIR/artifacts_post.sha256"
if [ "$SKIPPED_ANY" = "1" ]; then
  echo "EXTERNAL_KERNELS_REPLAY=PASS_PARTIAL"
else
  echo "EXTERNAL_KERNELS_REPLAY=PASS"
fi
