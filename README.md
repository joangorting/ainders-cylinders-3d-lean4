# Rigorous SE(3) Harmonic-SDP Packing Density Upper Bounds for Freely Rotating Finite Flat-Ended 3D Circular Cylinders

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark (ORCID: [0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))  
**License:** MIT

## Main Certified Results

| Aspect ratio $h = L/D$ | Four classical families ($h \le 4.36$) | Certified upper bound $U/10^9$ | Gap closure below $1$ toward $\pi/\sqrt{12}$ | Contact-shell leaves (`0` stuck) |
|---:|---:|---:|---:|---:|
| $3/4$ | $1.000000$ (trivial) | `0.960232252` | `42.71%` | `1,167,955` |
| $9/10$ | $1.000000$ (trivial) | `0.943955507` | `60.20%` | `971,965` |
| $1$ | $1.000000$ (trivial) | `0.946125014` | `57.87%` | `1,454,196` |
| $11/10$ | $1.000000$ (trivial) | `0.953202547` | `50.27%` | `2,051,469` |
| $5/4$ | $1.000000$ (trivial) | `0.971719681` | `30.38%` | `2,062,709` |

## Directory Structure

- `paper/` — Deterministic Tectonic LaTeX source, PDF (`2/2` bit-exact SHA-256 with `SOURCE_DATE_EPOCH=1798070400`), and build log (`0` warnings).
- `lean_repo/` — Pure Lean 4 (`v4.36.0` + Mathlib) formalization (`Challenge.lean`, `Solution.lean`, `CongruentCylinders/*`, `comparator.json`, `leanexport_targets.txt`, `nanoda_config.json`, `verify_external_kernels.sh`, `audit_lean_gates.py`, `test_lean_tamper.py`, `lean_verification_receipt.log`).
- `certs/` — Exact rational SDP/SOS certificates (`cert_*_L2D5.json`), exact rational kernel files (`qrat_*.txt`), compressed contact-shell binary proof trees (`shell_*.btree.gz`, little-endian 24-byte header `"CYL3BT01"`), and `shell_btree_raw.sha256`.
- `verifiers/` —
  - **Certificate-checking C++17 contact-shell verifiers** (trusted checker code; untrusted certificates) with independent interval arithmetic implementations, shared certificate semantics, and closely related exact arbitrary-precision header checks: `verify_shell_ieee.cpp` (IEEE-754 `FE_UPWARD` directed rounding with `FE_DFL_ENV` reset, gradual-underflow subnormal self-test, add/mul/sqr/inexact-scale/div self-tests, and FP exception checks) and `verify_shell_int128.cpp` (pure 128-bit integer $2^{-48}$ fixed-point arithmetic with exact 256-bit multiplication, zero floating-point types). Both verify $s < 1 + h^2$; the boundary $s = 1 + h^2$ (and all $s \ge 1 + h^2$) is unconditionally proved $\le 0$ in Lean (`CongruentCylinders.Cert.farfield_nonpos`).
  - **Zero-dependency Python exact-Q & canonical source-conformance auditor** (`verify_exact_q_independent.py`, immune to `python3 -O`): enforces strict JSON schema validation, checks all 155 `CholeskyNat` blocks, zero nonzero Fourier/DC/Far-Field polynomial residuals, canonical source conformance of `Challenge.lean` and `Defs.lean` (checking pinned SHA-256 digests and forbidding string literals, guillemets, elaboration overrides (`instance`/`OfNat`/`macro`/`syntax`/`local`), and nested namespaces; authoritative semantic linkage is proved inside Lean against an isolated `Init`-only `QratRef` module by `rfl`), verifies raw `.btree` SHA-256 digests on the same decompressed trees passed to the C++ verifiers, parses all 7,708,294 leaves, and rechecks 3,000 stratified sampled leaves in exact `Fraction` arithmetic.
  - **Adversarial tamper suite** (`test_shell_tamper.py`): 44 distinct shell forgeries $\times$ 2 C++ verifiers = 88 rejections + 24 isolated single-defect Python auditor/emitter forgeries (covering Lean source/elaboration decoys including `OfNat` instances, strict JSON schema/type/NaN/duplicate-key checks in both auditor and emitter, and Fourier block names) = 112 rejected subprocess controls (plus 12 Lean kernel-proved negative Boolean controls = 124 total negative controls).
  - **Standalone non-Lean replay driver** (`verify_all.sh`; supports `CXX`, `IEEE_FLAGS`, and `INT128_FLAGS` overrides for GNU GCC 15 or ASan+UBSan).
  - **Canonical Lean suite regenerator** (`emit_lean_suite.py`; Python 3.12+, requires all 5 certificates, atomic temp staging, supports `--out-dir DIR` for non-destructive byte-identical regeneration of the 14 emitted files in `lean_repo/`) and its helper single-certificate library/utility (`emit_lean_certs.py`).
  - **Untrusted offline utilities**: `bisector_prover.cpp` (untrusted contact-shell proof-tree generator; its outputs are never trusted and must pass the certificate-checking verifiers) and `classical_bounds.py` (classical baseline comparison table; requires NumPy and SciPy).
- `receipts/` — Multi-compiler C++ verification logs with full compiler commands and SHA-256 source/input digests (Apple Clang 21, GNU GCC 15, Clang ASan+UBSan), Python exact-Q log, 112-case tamper log, and Lean external-kernel logs across three independent Lean 4 kernel implementations (`lean`, `nanoda_bin`, `con-ron --verified --jobs=2`), `lake comparator` (run on macOS with `--inadvisably-no-sandbox` using Lean's default kernel; see `receipts/comparator.log`), 17/17 `.olean` and 51/51 full artifact (`.olean`/`.olean.private`/`.olean.server`) pre/post digests, and `exports.sha256` (`leanchecker --fresh Solution` is replayed directly via the command in Section 2 below; ~520 MiB uncompressed `challenge.ndjson` and `solution.ndjson` are omitted from this `<10 MiB` archive and regenerate deterministically via `bash lean_repo/verify_external_kernels.sh`).
- `MANIFEST.sha256` — SHA-256 integrity manifest covering every file in this release.

## Replay Instructions

### 1. Standalone C++, Exact-Q, Canonical Source-Conformance, and 112-Case Tamper Suite
(Requires `clang++` or `g++-15` and Python 3.12+; does not run Lean.)
```bash
bash verifiers/verify_all.sh
# Optional GNU GCC 15 or ASan+UBSan overrides:
# CXX=g++-15 bash verifiers/verify_all.sh
# IEEE_FLAGS="-O1 -g -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off -fsanitize=address,undefined -fno-omit-frame-pointer" \
# INT128_FLAGS="-O1 -g -std=c++17 -fsanitize=address,undefined -fno-omit-frame-pointer" bash verifiers/verify_all.sh
```

### 2. Pure Lean 4 Formalization (Requires Lean `v4.36.0` + Mathlib)
```bash
cd lean_repo
lake exe cache get          # Fetch prebuilt Mathlib .oleans on a clean machine
lake --wfail build CongruentCylinders Solution
lake env lean AxiomAudit.lean
python3 audit_lean_gates.py
python3 test_lean_tamper.py
lake env leanchecker --fresh Solution
```

### 3. External Lean 4 Kernels & Authoritative Lean `rfl` Linkage (`leanexport`, `lake comparator`, `nanoda_bin`, `con-ron`)
The external checker binaries (`leanexport`, `nanoda_bin`, `con-ron`) are bundled in the Lean `v4.36.0` toolchain `bin/` directory (`dirname "$(lake env which lean)"`). Run the shipped path-neutral replay script (which first runs `lake --wfail build`, compiles 5/5 `Solution` `rfl` proofs for coefficients/height/$R_2$ and 5/5 isolated `Challenge` `rfl` proofs, exports using the 38-name `lean_repo/leanexport_targets.txt`, verifies all 3 SHA-256 digests against `receipts/exports.sha256`, and runs `comparator`, `nanoda_bin`, and `con-ron --verified --jobs=2`):
```bash
bash lean_repo/verify_external_kernels.sh /tmp/cyl_ext_kernels
```

### 4. Deterministic PDF Rebuild (Requires Tectonic `0.17.0`)
```bash
cd paper
SOURCE_DATE_EPOCH=1798070400 tectonic congruent_cylinders_3d_packing.tex
```

### 5. Canonical Byte-Identical Lean Suite Regeneration (Requires Python 3.12+)
```bash
python3 verifiers/emit_lean_suite.py --out-dir /tmp/lean_regen_check
```

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
