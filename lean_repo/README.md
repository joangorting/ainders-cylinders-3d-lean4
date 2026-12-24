# Congruent 3D Finite Circular Cylinder Packing Bounds (Lean 4 + Dual-Backend Contact-Shell Verifiers)

This repository formally verifies five conditional implications establishing $\mathrm{SE}(3)$
harmonic--SDP upper bounds on the three-dimensional congruent (freely rotating) packing density
$\delta_{\mathrm{cong}}(C_h)$ of unit-diameter finite flat-ended circular cylinders
$C_h = D^2(1/2) \times [-h/2, h/2]$ at five aspect ratios (with specification `sorry` placeholders
confined exclusively to `Challenge.lean`, zero `sorry` in `Solution.lean`, and external trusted
C++ certificate checkers supplying the compact-shell premises):

| Aspect ratio $h = L/D$ | Certified upper bound $U/10^9$ | Gap closure below $1$ toward $\pi/\sqrt{12}$ |
|---:|---:|---:|
| $3/4$ | `0.960232252` | `42.71%` |
| $9/10$ | `0.943955507` | `60.20%` |
| $1$ | `0.946125014` | `57.87%` |
| $11/10$ | `0.953202547` | `50.27%` |
| $5/4$ | `0.971719681` | `30.38%` |

## Hybrid Verification Architecture

1. **Pure Lean 4 Proof Closure (`v4.36.0` + Mathlib):** `Challenge.lean` (pure Mathlib imports only)
   states the five conditional theorems and `Solution.lean` formally proves them with zero `sorry`,
   zero custom `axiom`, zero `native_decide`, zero `Float`, and standard axioms only (`propext`,
   `Classical.choice`, `Quot.sound`). The proof closure covers the abstract $\mathrm{SE}(3)$
   Cohn--Elkies packing theorem (`CongruentCylinders.deltaCong_le_of_kernel`), concrete
   polynomial--Gaussian Poisson summation (`CongruentCylinders.poissonPair_kernel`), cylinder volume
   $\pi h / 4$ (`CongruentCylinders.volume_CylRot`), all Fourier PSD blocks ($m = 0,\dots,4$;
   certified PSD via `CongruentCylinders.psdOK_sound`), frequency-zero Legendre nonnegativity, the
   $21$-block $D_4$-symmetric far-field Putinar SOS (`CongruentCylinders.Cert.farfield_nonpos`,
   covering all $\|x\|^2 \ge 1 + h^2$ including the boundary $\|x\|^2 = 1 + h^2$), exact rational
   polynomial matching (`evalMonoList`), and the singularity-free orthonormal bisector-frame
   reduction (`CongruentCylinders.bisector_shell_reduction`). Verification spans **three independent
   Lean 4 kernel implementations** (`lean`, `nanoda_bin`, `con-ron --verified --jobs=2`) plus a
   fresh environment replay (`leanchecker --fresh`) and `lake comparator` (run on macOS with
   `--inadvisably-no-sandbox` using Lean's default kernel because Linux `bwrap` sandboxing is
   unavailable on macOS; independent kernel checking is performed directly via `nanoda_bin` and
   `con-ron --verified`).
2. **Dual-Backend Certificate-Checking Contact-Shell Verifiers:** The contact-shell premises for
   all $s < 1 + h^2$ on the exact same rational polynomials `qrat_<tag>.txt` (authoritatively linked
   to both `Solution` and isolated `Challenge` by compiled Lean `rfl` proofs in
   `verify_external_kernels.sh`) are discharged with zero unresolved regions by two trusted C++17
   certificate-checking verifiers with independent interval arithmetic implementations and shared
   certificate semantics: an IEEE-754 `FE_UPWARD` directed-rounding verifier
   (`verify_shell_ieee.cpp`) and a pure 128-bit integer ($2^{-48}$) zero-float verifier
   (`verify_shell_int128.cpp`), passed across Apple Clang 21, GNU GCC 15, and Clang ASan+UBSan,
   corroborated by `verify_exact_q_independent.py` and 124 adversarial negative controls (88 C++
   shell + 24 Python auditor/emitter rejected subprocesses + 12 Lean kernel-proved negative Boolean
   controls). The boundary $s = 1 + h^2$ itself is unconditionally covered by
   `CongruentCylinders.Cert.farfield_nonpos`.

## Quick Verification

```bash
lake exe cache get          # Fetch prebuilt Mathlib .oleans on a clean machine
lake --wfail build CongruentCylinders Solution
lake env lean AxiomAudit.lean
python3 audit_lean_gates.py
python3 test_lean_tamper.py
lake env leanchecker --fresh Solution
```

## External Kernels & Authoritative Lean `rfl` Linkage Replay

All external kernel binaries (`leanexport`, `nanoda_bin`, `con-ron`) are located in the Lean `v4.36.0`
toolchain `bin/` directory. Replay the clean project `--wfail` build (deleting project `.olean`/`.ir` artifacts before rebuilding over prebuilt Mathlib), isolated `Init`-only `QratRef` compilation, 5/5 `Solution` + 5/5 isolated
`Challenge` `rfl` linkage proofs, 38-target `leanexport` with automated SHA-256 verification
against `../receipts/exports.sha256`, `lake comparator`, `nanoda_bin`, and
`con-ron --verified --jobs=2`:

```bash
bash verify_external_kernels.sh /tmp/cyl_ext_kernels
```

## License

Released under the [MIT License](LICENSE).
