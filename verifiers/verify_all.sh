#!/usr/bin/env bash
# Standalone non-Lean verification driver (C++ contact-shell verifiers + exact-Q/Lean-link Python auditor + 112-case tamper suite).
# Optional env overrides: CXX (default clang++), IEEE_FLAGS, INT128_FLAGS (e.g. for GNU GCC 15 or ASan+UBSan).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd -P)"
TMP="$(mktemp -d /tmp/cyl_verify.XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

CXX="${CXX:-clang++}"
IEEE_FLAGS="${IEEE_FLAGS:--O3 -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off}"
INT128_FLAGS="${INT128_FLAGS:--O3 -std=c++17}"

echo "=== 0. Checking release MANIFEST.sha256 ==="
(cd "$ROOT" && shasum -a 256 -c MANIFEST.sha256 > /dev/null)
echo "MANIFEST_OK ($(wc -l < "$ROOT/MANIFEST.sha256" | tr -d ' ') files)"

echo "=== 1. Compiling Verifier A (IEEE-754 FE_UPWARD) & Verifier B (Pure __int128 zero-float) ==="
echo "CXX=$CXX | IEEE_FLAGS=$IEEE_FLAGS | INT128_FLAGS=$INT128_FLAGS"
$CXX $IEEE_FLAGS "$ROOT/verifiers/verify_shell_ieee.cpp" -o "$TMP/verify_ieee"
$CXX $INT128_FLAGS "$ROOT/verifiers/verify_shell_int128.cpp" -o "$TMP/verify_int128"
shasum -a 256 "$ROOT/verifiers/verify_shell_ieee.cpp" "$ROOT/verifiers/verify_shell_int128.cpp"

echo "=== 2. Decompressing .btree.gz and checking raw SHA-256 integrity ==="
mkdir -p "$TMP/btrees"
for t in h3_4 h9_10 h1 h11_10 h5_4; do
  gzip -dc "$ROOT/certs/shell_${t}.btree.gz" > "$TMP/btrees/shell_${t}.btree"
done
(cd "$TMP/btrees" && shasum -a 256 -c "$ROOT/certs/shell_btree_raw.sha256")

echo "=== 3. Running Verifier A (IEEE-754 FE_UPWARD) on all 5 certificates ==="
for t in h3_4 h9_10 h1 h11_10 h5_4; do
  "$TMP/verify_ieee" "$ROOT/certs/qrat_${t}.txt" "$TMP/btrees/shell_${t}.btree"
done

echo "=== 4. Running Verifier B (Pure __int128 SHIFT=48 zero-float) on all 5 certificates ==="
for t in h3_4 h9_10 h1 h11_10 h5_4; do
  "$TMP/verify_int128" "$ROOT/certs/qrat_${t}.txt" "$TMP/btrees/shell_${t}.btree"
done

echo "=== 5. Running zero-dependency Python exact-Q & canonical Lean-link auditor on the exact same btrees ==="
PYTHONDONTWRITEBYTECODE=1 python3 -O "$ROOT/verifiers/verify_exact_q_independent.py" --btree-dir "$TMP/btrees" h3_4 h9_10 h1 h11_10 h5_4

echo "=== 6. Running 112/112 adversarial tamper rejection suite (88 C++ shell + 24 Python auditor/emitter) ==="
PYTHONDONTWRITEBYTECODE=1 VERIFY_IEEE_BIN="$TMP/verify_ieee" VERIFY_INT128_BIN="$TMP/verify_int128" \
  TAMPER_QRAT="$ROOT/certs/qrat_h1.txt" TAMPER_BTREE="$TMP/btrees/shell_h1.btree" \
  python3 "$ROOT/verifiers/test_shell_tamper.py"

echo "ALL_STANDALONE_CHECKS=PASS"
