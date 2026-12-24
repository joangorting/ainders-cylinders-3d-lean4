/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CongruentCylinders.HermiteFourier
public import CongruentCylinders.Poly4SNat
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Fourier transforms of the invariant kernels

A kernel is `Q(‖x‖², ⟪x,u⟫, ⟪x,v⟫, ⟪u,v⟫) exp(-a ‖x‖²)`, with `Q` a four-variable polynomial.

* `PoissonPair f g` records Poisson summation over all cubic lattices `L ℤ³`, with real dual side.
* `fT` is the linear operator on `ℝ[X₀,X₁,X₂]` sending a monomial to a product of signed Hermite
  polynomials. It intertwines multiplication by `X i` with `∂ᵢ - 2 Xᵢ`.
* `hat4` computes `fT` on kernels by exact `Nat` arithmetic on coefficients (`fT_p4Ev`).
* `poissonPair_kernel` combines these into the Fourier transform of the kernel.
-/

@[expose] public section

namespace CongruentCylinders

open Real MeasureTheory
open scoped BigOperators

/-! ## Three-dimensional Poisson summation -/

/-- Embed `ℤ³` into `ℝ³`. -/
def intVec (n : ℤ × ℤ × ℤ) : Fin 3 → ℝ := ![(n.1 : ℝ), (n.2.1 : ℝ), (n.2.2 : ℝ)]

@[simp] lemma intVec_0 (n : ℤ × ℤ × ℤ) : intVec n 0 = (n.1 : ℝ) := rfl
@[simp] lemma intVec_1 (n : ℤ × ℤ × ℤ) : intVec n 1 = (n.2.1 : ℝ) := rfl
@[simp] lemma intVec_2 (n : ℤ × ℤ × ℤ) : intVec n 2 = (n.2.2 : ℝ) := rfl

/-- The phase `2π ⟨m, y⟩ / L`. -/
noncomputable def phase (L : ℝ) (y : Fin 3 → ℝ) (m : ℤ × ℤ × ℤ) : ℝ :=
  2 * π * (m.1 * y 0 + m.2.1 * y 1 + m.2.2 * y 2) / L

/-- Poisson summation over every cubic lattice `L ℤ³` and every translate, for a function `f` with
real, even Fourier transform `g`. -/
def PoissonPair (f g : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ y : Fin 3 → ℝ,
    (Summable fun n : ℤ × ℤ × ℤ => f (fun i => y i + L * intVec n i)) ∧
    (Summable fun m : ℤ × ℤ × ℤ => |g (fun i => intVec m i / L)|) ∧
    ∑' n : ℤ × ℤ × ℤ, f (fun i => y i + L * intVec n i) =
      1 / L ^ 3 * ∑' m : ℤ × ℤ × ℤ, g (fun i => intVec m i / L) * Real.cos (phase L y m)

lemma PoissonPair.summable_cos {f g : (Fin 3 → ℝ) → ℝ} (h : PoissonPair f g) {L : ℝ} (hL : 0 < L)
    (y : Fin 3 → ℝ) :
    Summable fun m : ℤ × ℤ × ℤ => g (fun i => intVec m i / L) * Real.cos (phase L y m) := by
  refine Summable.of_norm_bounded (h L hL y).2.1 fun m => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

lemma PoissonPair.zero : PoissonPair (fun _ => 0) (fun _ => 0) := by
  intro L _ y
  simp [summable_zero]

lemma PoissonPair.add {f₁ g₁ f₂ g₂ : (Fin 3 → ℝ) → ℝ} (h₁ : PoissonPair f₁ g₁)
    (h₂ : PoissonPair f₂ g₂) : PoissonPair (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  intro L hL y
  obtain ⟨a₁, b₁, c₁⟩ := h₁ L hL y
  obtain ⟨a₂, b₂, c₂⟩ := h₂ L hL y
  refine ⟨a₁.add a₂, Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun _ => abs_add_le _ _) (b₁.add b₂), ?_⟩
  rw [a₁.tsum_add a₂, c₁, c₂, ← mul_add,
    ← (h₁.summable_cos hL y).tsum_add (h₂.summable_cos hL y)]
  simp_rw [add_mul]

lemma PoissonPair.const_mul {f g : (Fin 3 → ℝ) → ℝ} (h : PoissonPair f g) (r : ℝ) :
    PoissonPair (fun x => r * f x) (fun x => r * g x) := by
  intro L hL y
  obtain ⟨a, b, c⟩ := h L hL y
  refine ⟨a.mul_left r, ?_, ?_⟩
  · simp_rw [abs_mul]
    exact b.mul_left _
  · simp_rw [mul_assoc r]
    rw [tsum_mul_left, tsum_mul_left, c]
    ring

lemma PoissonPair.sum {ι : Type*} (s : Finset ι) {f g : ι → (Fin 3 → ℝ) → ℝ}
    (h : ∀ i ∈ s, PoissonPair (f i) (g i)) :
    PoissonPair (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PoissonPair.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma tsum_triple {F₁ F₂ F₃ : ℤ → ℂ} (h₁ : Summable fun n => ‖F₁ n‖)
    (h₂ : Summable fun n => ‖F₂ n‖) (h₃ : Summable fun n => ‖F₃ n‖) :
    (Summable fun n : ℤ × ℤ × ℤ => ‖F₁ n.1 * (F₂ n.2.1 * F₃ n.2.2)‖) ∧
    ∑' n : ℤ × ℤ × ℤ, F₁ n.1 * (F₂ n.2.1 * F₃ n.2.2) =
      (∑' n, F₁ n) * ((∑' n, F₂ n) * ∑' n, F₃ n) := by
  have h23 : Summable fun p : ℤ × ℤ => ‖F₂ p.1 * F₃ p.2‖ := h₂.mul_norm h₃
  refine ⟨h₁.mul_norm h23, ?_⟩
  rw [tsum_mul_tsum_of_summable_norm h₂ h₃, tsum_mul_tsum_of_summable_norm h₁ h23]

/-- Poisson summation for a monomial of even degree `2 K` times a Gaussian. -/
lemma poissonPair_monomial {a : ℝ} (ha : 0 < a) (n : Fin 3 → ℕ) (K : ℕ)
    (hK : n 0 + n 1 + n 2 = 2 * K) :
    PoissonPair
      (fun x => gaussMon a (n 0) (x 0) * (gaussMon a (n 1) (x 1) * gaussMon a (n 2) (x 2)))
      (fun ξ => Real.sqrt (π / a) ^ 3 * (-1 / (4 * a)) ^ K *
        (polyGauss (hP (n 0)) 1 (π / Real.sqrt a * ξ 0) *
          (polyGauss (hP (n 1)) 1 (π / Real.sqrt a * ξ 1) *
            polyGauss (hP (n 2)) 1 (π / Real.sqrt a * ξ 2)))) := by
  intro L hL y
  obtain ⟨sL, eL⟩ := tsum_triple (summable_gaussMon_shift ha hL (n 0) (y 0))
    (summable_gaussMon_shift ha hL (n 1) (y 1)) (summable_gaussMon_shift ha hL (n 2) (y 2))
  obtain ⟨sR, eR⟩ := tsum_triple (summable_gaussMonHat ha hL (n 0) (y 0))
    (summable_gaussMonHat ha hL (n 1) (y 1)) (summable_gaussMonHat ha hL (n 2) (y 2))
  set g : (Fin 3 → ℝ) → ℝ := fun ξ => Real.sqrt (π / a) ^ 3 * (-1 / (4 * a)) ^ K *
        (polyGauss (hP (n 0)) 1 (π / Real.sqrt a * ξ 0) *
          (polyGauss (hP (n 1)) 1 (π / Real.sqrt a * ξ 1) *
            polyGauss (hP (n 2)) 1 (π / Real.sqrt a * ξ 2))) with hg
  have hI : (Complex.I / (2 * Real.sqrt a)) ^ (n 0) * (Complex.I / (2 * Real.sqrt a)) ^ (n 1) *
      (Complex.I / (2 * Real.sqrt a)) ^ (n 2) = (((-1 / (4 * a)) ^ K : ℝ) : ℂ) := by
    rw [← pow_add, ← pow_add, hK, pow_mul, div_pow, Complex.I_sq, mul_pow,
      ← Complex.ofReal_pow, Real.sq_sqrt ha.le]
    push_cast
    norm_num
  have hR : ∀ m : ℤ × ℤ × ℤ,
      (gaussMonHat a (n 0) (m.1 / L) * chr L (y 0) m.1) *
        ((gaussMonHat a (n 1) (m.2.1 / L) * chr L (y 1) m.2.1) *
          (gaussMonHat a (n 2) (m.2.2 / L) * chr L (y 2) m.2.2)) =
      (g (fun i => intVec m i / L) : ℂ) * Complex.exp ((phase L y m : ℝ) * Complex.I) := by
    intro m
    have he : chr L (y 0) m.1 * chr L (y 1) m.2.1 * chr L (y 2) m.2.2 =
        Complex.exp ((phase L y m : ℝ) * Complex.I) := by
      rw [chr, chr, chr, ← Complex.exp_add, ← Complex.exp_add, phase]
      congr 1
      push_cast
      ring
    rw [← he, hg]
    simp only [gaussMonHat, intVec_0, intVec_1, intVec_2]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hI]
    push_cast
    ring
  have hre : ∀ m : ℤ × ℤ × ℤ,
      ((g (fun i => intVec m i / L) : ℂ) * Complex.exp ((phase L y m : ℝ) * Complex.I)).re =
      g (fun i => intVec m i / L) * Real.cos (phase L y m) := by
    intro m
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hR] at sR eR
  refine ⟨?_, ?_, ?_⟩
  · refine (Complex.reCLM.summable sL.of_norm).congr fun m => ?_
    simp [← Complex.ofReal_mul]
  · refine sR.congr fun m => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · have hP := congr_arg Complex.re
      (eL.trans (by
        rw [poisson_gaussMon ha hL, poisson_gaussMon ha hL, poisson_gaussMon ha hL] :
        _ = (((1 / L : ℝ) : ℂ) * ∑' m : ℤ, gaussMonHat a (n 0) (m / L) * chr L (y 0) m) *
          ((((1 / L : ℝ) : ℂ) * ∑' m : ℤ, gaussMonHat a (n 1) (m / L) * chr L (y 1) m) *
          (((1 / L : ℝ) : ℂ) * ∑' m : ℤ, gaussMonHat a (n 2) (m / L) * chr L (y 2) m))))
    rw [show ∀ A B C : ℂ, (((1 / L : ℝ) : ℂ) * A) * ((((1 / L : ℝ) : ℂ) * B) *
        (((1 / L : ℝ) : ℂ) * C)) = ((1 / L ^ 3 : ℝ) : ℂ) * (A * (B * C)) by
          intro A B C; push_cast; ring,
      ← eR, Complex.re_ofReal_mul, Complex.re_tsum sR.of_norm, Complex.re_tsum sL.of_norm] at hP
    simp_rw [hre] at hP
    rw [← hP]
    refine tsum_congr fun m => ?_
    simp [← Complex.ofReal_mul]

/-! ## The operator `fT` -/

/-- Real polynomials in the coordinates of `ℝ³`. -/
abbrev MP := MvPolynomial (Fin 3) ℝ

open MvPolynomial in
/-- Image of the monomial `X^m`: a product of signed Hermite polynomials. -/
noncomputable def hMon (m : Fin 3 →₀ ℕ) : MP :=
  Polynomial.aeval (X 0) (hP (m 0)) * Polynomial.aeval (X 1) (hP (m 1)) *
    Polynomial.aeval (X 2) (hP (m 2))

/-- The linear operator with `fT (X^m) = hMon m`. -/
noncomputable def fT : MP →ₗ[ℝ] MP := (MvPolynomial.basisMonomials (Fin 3) ℝ).constr ℝ hMon

/-- The operator `∂ᵢ - 2 Xᵢ`. -/
noncomputable def dOp (i : Fin 3) : MP →ₗ[ℝ] MP :=
  (MvPolynomial.pderiv i).toLinearMap - LinearMap.mulLeft ℝ (2 * MvPolynomial.X i)

lemma dOp_apply (i : Fin 3) (P : MP) :
    dOp i P = MvPolynomial.pderiv i P - 2 * MvPolynomial.X i * P := rfl

lemma fT_monomial (m : Fin 3 →₀ ℕ) : fT (MvPolynomial.monomial m 1) = hMon m := by
  have h := (MvPolynomial.basisMonomials (Fin 3) ℝ).constr_basis ℝ hMon m
  rwa [MvPolynomial.coe_basisMonomials] at h

lemma pderiv_aeval_X (i j : Fin 3) (p : Polynomial ℝ) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X j : MP) p) =
      Polynomial.aeval (MvPolynomial.X j : MP) (Polynomial.derivative p) *
        MvPolynomial.pderiv i (MvPolynomial.X j) := by
  rw [Derivation.map_aeval, smul_eq_mul]

lemma aeval_hP_succ (j : Fin 3) (n : ℕ) :
    Polynomial.aeval (MvPolynomial.X j : MP) (hP (n + 1)) =
      Polynomial.aeval (MvPolynomial.X j : MP) (Polynomial.derivative (hP n)) -
        2 * MvPolynomial.X j * Polynomial.aeval (MvPolynomial.X j : MP) (hP n) := by
  rw [hP, map_sub, map_mul, map_mul, Polynomial.aeval_X, map_ofNat]

/-- `fT` intertwines multiplication by `X i` with `∂ᵢ - 2 Xᵢ`. -/
lemma fT_X_mul (i : Fin 3) (P : MP) : fT (MvPolynomial.X i * P) = dOp i (fT P) := by
  have h : fT ∘ₗ LinearMap.mulLeft ℝ (MvPolynomial.X i) = dOp i ∘ₗ fT := by
    refine (MvPolynomial.basisMonomials (Fin 3) ℝ).ext fun m => ?_
    simp only [LinearMap.comp_apply, MvPolynomial.coe_basisMonomials, LinearMap.mulLeft_apply]
    rw [fT_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, fT_monomial, dOp_apply]
    unfold hMon
    fin_cases i <;>
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, add_comm 1, aeval_hP_succ] <;> ring
  exact congr_fun (congr_arg DFunLike.coe h) P

/-- The polynomial `‖x‖²`. -/
noncomputable def nrm : MP :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2

/-- The linear form `⟨x, w⟩`. -/
noncomputable def lin (w : Fin 3 → ℝ) : MP :=
  MvPolynomial.C (w 0) * MvPolynomial.X 0 + MvPolynomial.C (w 1) * MvPolynomial.X 1 +
    MvPolynomial.C (w 2) * MvPolynomial.X 2

/-- Directional version of `dOp`. -/
noncomputable def dirOp (w : Fin 3 → ℝ) (P : MP) : MP := ∑ i, MvPolynomial.C (w i) * dOp i P

/-- `∑ᵢ (∂ᵢ - 2 Xᵢ)²`. -/
noncomputable def lapOp (P : MP) : MP := ∑ i, dOp i (dOp i P)

lemma fT_C_mul (r : ℝ) (P : MP) : fT (MvPolynomial.C r * P) = MvPolynomial.C r * fT P := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]

lemma fT_lin_mul (w : Fin 3 → ℝ) (P : MP) : fT (lin w * P) = dirOp w (fT P) := by
  rw [lin, add_mul, add_mul, map_add, map_add, mul_assoc, mul_assoc, mul_assoc, fT_C_mul,
    fT_C_mul, fT_C_mul, fT_X_mul, fT_X_mul, fT_X_mul, dirOp, Fin.sum_univ_three]

lemma fT_nrm_mul (P : MP) : fT (nrm * P) = lapOp (fT P) := by
  rw [nrm, add_mul, add_mul, map_add, map_add, pow_two, pow_two, pow_two, mul_assoc, mul_assoc,
    mul_assoc]
  simp only [fT_X_mul, lapOp, Fin.sum_univ_three]

lemma dirOp_zero (w : Fin 3 → ℝ) : dirOp w 0 = 0 := by simp [dirOp]

lemma dirOp_add (w : Fin 3 → ℝ) (P Q : MP) : dirOp w (P + Q) = dirOp w P + dirOp w Q := by
  simp [dirOp, mul_add, Finset.sum_add_distrib]

lemma lapOp_zero : lapOp 0 = 0 := by simp [lapOp]

lemma lapOp_add (P Q : MP) : lapOp (P + Q) = lapOp P + lapOp Q := by
  simp [lapOp, Finset.sum_add_distrib]

/-! ## Exact action on coefficients -/

/-- `∂_u - 2⟨x,u⟩` on terms `c ‖x‖^(2k) ⟨x,u⟩^a ⟨x,v⟩^b η^j`. -/
def opA (t : Term) : SP :=
  let (c, k, a, b, j) := t
  [(sNatMul (.m 2) c, k, a + 1, b, j), (sNatMul (.p (2 * k)) c, k - 1, a + 1, b, j),
    (sNatMul (.p a) c, k, a - 1, b, j), (sNatMul (.p b) c, k, a, b - 1, j + 1)]

/-- `∂_v - 2⟨x,v⟩` on terms. -/
def opB (t : Term) : SP :=
  let (c, k, a, b, j) := t
  [(sNatMul (.m 2) c, k, a, b + 1, j), (sNatMul (.p (2 * k)) c, k - 1, a, b + 1, j),
    (sNatMul (.p b) c, k, a, b - 1, j), (sNatMul (.p a) c, k, a - 1, b, j + 1)]

/-- `∑ᵢ (∂ᵢ - 2 Xᵢ)²` on terms. -/
def opR (t : Term) : SP :=
  let (c, k, a, b, j) := t
  [(sNatMul (.p 4) c, k + 1, a, b, j), (sNatMul (.m (6 + 4 * (2 * k + a + b))) c, k, a, b, j),
    (sNatMul (.p (4 * k * (k - 1) + 6 * k + 4 * k * (a + b))) c, k - 1, a, b, j),
    (sNatMul (.p (a * (a - 1))) c, k, a - 1 - 1, b, j),
    (sNatMul (.p (b * (b - 1))) c, k, a, b - 1 - 1, j),
    (sNatMul (.p (2 * a * b)) c, k, a - 1, b - 1, j + 1)]

/-- Apply a term operator to a dense polynomial. -/
def applyOp (op : Term → SP) (P : P4) : P4 := insSP (bindSP op (toSP P)) []

/-- Horner evaluation of the operator polynomial, one variable at a time. -/
def hat2 : P2 → P4
  | [] => []
  | r :: rs => p4Add [[[r]]] (applyOp opB (hat2 rs))

def hat3 : P3 → P4
  | [] => []
  | r :: rs => p4Add (hat2 r) (applyOp opA (hat3 rs))

/-- Exact coefficient-level Fourier operator. -/
def hat4 : P4 → P4
  | [] => []
  | r :: rs => p4Add (hat3 r) (applyOp opR (hat4 rs))

lemma SNat.toReal_p (n : ℕ) : (SNat.p n).toReal = n := rfl
lemma SNat.toReal_m (n : ℕ) : (SNat.m n).toReal = -n := rfl

section Action

open MvPolynomial

variable {u v : Fin 3 → ℝ} {η : ℝ}

lemma pderiv_nrm (i : Fin 3) : pderiv i nrm = 2 * X i := by
  fin_cases i <;> simp [nrm, pderiv_X]

lemma pderiv_lin (w : Fin 3 → ℝ) (i : Fin 3) : pderiv i (lin w) = C (w i) := by
  fin_cases i <;> simp [lin, pderiv_X]

/-- The monomial `‖x‖^(2k) ⟨x,u⟩^a ⟨x,v⟩^b`. -/
noncomputable def invMon (u v : Fin 3 → ℝ) (k a b : ℕ) : MP := nrm ^ k * lin u ^ a * lin v ^ b

lemma pderiv_invMon (i : Fin 3) (k a b : ℕ) :
    pderiv i (invMon u v k a b) = 2 * (k : MP) * X i * invMon u v (k - 1) a b +
      (a : MP) * C (u i) * invMon u v k (a - 1) b +
      (b : MP) * C (v i) * invMon u v k a (b - 1) := by
  simp only [invMon, Derivation.leibniz, Derivation.leibniz_pow, pderiv_nrm, pderiv_lin,
    smul_eq_mul, nsmul_eq_mul]
  ring

lemma nat_mul_pow_pred (Y : MP) (n : ℕ) : (n : MP) * (Y * Y ^ (n - 1)) = n * Y ^ n := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, ← pow_succ']

lemma shift_k (k a b : ℕ) :
    (k : MP) * (nrm * invMon u v (k - 1) a b) = k * invMon u v k a b := by
  simp only [invMon]
  linear_combination (lin u ^ a * lin v ^ b) * nat_mul_pow_pred nrm k

lemma shift_a (k a b : ℕ) :
    (a : MP) * (lin u * invMon u v k (a - 1) b) = a * invMon u v k a b := by
  simp only [invMon]
  linear_combination (nrm ^ k * lin v ^ b) * nat_mul_pow_pred (lin u) a

lemma shift_b (k a b : ℕ) :
    (b : MP) * (lin v * invMon u v k a (b - 1)) = b * invMon u v k a b := by
  simp only [invMon]
  linear_combination (nrm ^ k * lin u ^ a) * nat_mul_pow_pred (lin v) b

lemma tEv_eq (t : Term) : tEv nrm (lin u) (lin v) (C η : MP) t =
    C (t.1.toReal * η ^ t.2.2.2.2) * invMon u v t.2.1 t.2.2.1 t.2.2.2.1 := by
  simp only [tEv, cEv, invMon, algebraMap_eq, C_mul, C_pow]
  ring

lemma sum_C_sq {w z : Fin 3 → ℝ} {r : ℝ} (h : w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = r) :
    (C (w 0) * C (z 0) + C (w 1) * C (z 1) + C (w 2) * C (z 2) : MP) = C r := by
  rw [← h]; simp

lemma opA_spec (hu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1)
    (huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = η) (t : Term) :
    dirOp u (tEv nrm (lin u) (lin v) (C η : MP) t) =
      spEv nrm (lin u) (lin v) (C η : MP) (opA t) := by
  obtain ⟨c, k, a, b, j⟩ := t
  have h1 := sum_C_sq hu
  rw [C_1] at h1
  have h2 := sum_C_sq huv
  simp only [opA, spEv, tEv_eq, dirOp, dOp_apply, Fin.sum_univ_three, Derivation.leibniz,
    pderiv_C, mul_zero, add_zero, smul_eq_mul, pderiv_invMon, sNatMul_toReal]
  have e1 : ∀ k', invMon u v k' (a + 1) b = lin u * invMon u v k' a b := fun k' => by
    simp only [invMon]; ring
  rw [e1, e1]
  have e2 : lin u = C (u 0) * X 0 + C (u 1) * X 1 + C (u 2) * X 2 := rfl
  simp only [SNat.toReal_p, SNat.toReal_m, C_mul, map_neg, map_natCast, pow_succ, Nat.cast_mul, Nat.cast_ofNat,
    map_ofNat]
  linear_combination
    (C c.toReal * C (η ^ j) * a * invMon u v k (a - 1) b) * h1 +
    (C c.toReal * C (η ^ j) * b * invMon u v k a (b - 1)) * h2 +
    (C c.toReal * C (η ^ j) * (2 * invMon u v k a b - 2 * k * invMon u v (k - 1) a b)) * e2

lemma opB_spec (hv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1)
    (huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = η) (t : Term) :
    dirOp v (tEv nrm (lin u) (lin v) (C η : MP) t) =
      spEv nrm (lin u) (lin v) (C η : MP) (opB t) := by
  obtain ⟨c, k, a, b, j⟩ := t
  have h1 := sum_C_sq hv
  rw [C_1] at h1
  have h2 := sum_C_sq huv
  simp only [opB, spEv, tEv_eq, dirOp, dOp_apply, Fin.sum_univ_three, Derivation.leibniz,
    pderiv_C, mul_zero, add_zero, smul_eq_mul, pderiv_invMon, sNatMul_toReal]
  have e1 : ∀ k', invMon u v k' a (b + 1) = lin v * invMon u v k' a b := fun k' => by
    simp only [invMon]; ring
  rw [e1, e1]
  have e2 : lin v = C (v 0) * X 0 + C (v 1) * X 1 + C (v 2) * X 2 := rfl
  simp only [SNat.toReal_p, SNat.toReal_m, C_mul, map_neg, map_natCast, pow_succ, Nat.cast_mul, Nat.cast_ofNat,
    map_ofNat]
  linear_combination
    (C c.toReal * C (η ^ j) * b * invMon u v k a (b - 1)) * h1 +
    (C c.toReal * C (η ^ j) * a * invMon u v k (a - 1) b) * h2 +
    (C c.toReal * C (η ^ j) * (2 * invMon u v k a b - 2 * k * invMon u v (k - 1) a b)) * e2

lemma opR_spec (hu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1)
    (hv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1)
    (huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = η) (t : Term) :
    lapOp (tEv nrm (lin u) (lin v) (C η : MP) t) =
      spEv nrm (lin u) (lin v) (C η : MP) (opR t) := by
  obtain ⟨c, k, a, b, j⟩ := t
  have h1 := sum_C_sq hu
  rw [C_1] at h1
  have h2 := sum_C_sq hv
  rw [C_1] at h2
  have h3 := sum_C_sq huv
  have hN : nrm = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := rfl
  have hU : lin u = C (u 0) * X 0 + C (u 1) * X 1 + C (u 2) * X 2 := rfl
  have hV : lin v = C (v 0) * X 0 + C (v 1) * X 1 + C (v 2) * X 2 := rfl
  -- coordinatewise expansion
  have key : ∀ i, dOp i (dOp i (invMon u v k a b)) =
      2 * (k : MP) * invMon u v (k - 1) a b +
      2 * (k : MP) * X i * (2 * ((k - 1 : ℕ) : MP) * X i * invMon u v (k - 1 - 1) a b +
        (a : MP) * C (u i) * invMon u v (k - 1) (a - 1) b + (b : MP) * C (v i) * invMon u v (k - 1) a (b - 1)) +
      (a : MP) * C (u i) * (2 * (k : MP) * X i * invMon u v (k - 1) (a - 1) b +
        ((a - 1 : ℕ) : MP) * C (u i) * invMon u v k (a - 1 - 1) b +
        (b : MP) * C (v i) * invMon u v k (a - 1) (b - 1)) +
      (b : MP) * C (v i) * (2 * (k : MP) * X i * invMon u v (k - 1) a (b - 1) +
        (a : MP) * C (u i) * invMon u v k (a - 1) (b - 1) +
        ((b - 1 : ℕ) : MP) * C (v i) * invMon u v k a (b - 1 - 1)) -
      2 * invMon u v k a b -
      4 * X i * (2 * (k : MP) * X i * invMon u v (k - 1) a b + (a : MP) * C (u i) * invMon u v k (a - 1) b +
        (b : MP) * C (v i) * invMon u v k a (b - 1)) +
      4 * X i ^ 2 * invMon u v k a b := by
    intro i
    have hX : pderiv i (X i : MP) = 1 := by simp
    have h2' : pderiv i (2 : MP) = 0 := by
      rw [show (2 : MP) = C 2 from (map_ofNat C 2).symm, pderiv_C]
    have hn : ∀ n : ℕ, pderiv i (n : MP) = 0 := fun n => by
      rw [show (n : MP) = C (n : ℝ) from (map_natCast C n).symm, pderiv_C]
    simp only [dOp_apply, map_sub, map_add, Derivation.leibniz, pderiv_invMon, pderiv_C, hX, h2',
      hn, smul_eq_mul]
    ring
  have hlap : lapOp (tEv nrm (lin u) (lin v) (C η : MP) (c, k, a, b, j)) =
      C (c.toReal * η ^ j) * ∑ i, dOp i (dOp i (invMon u v k a b)) := by
    rw [tEv_eq, lapOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_C_mul, map_smul, map_smul, smul_eq_C_mul]
  rw [hlap]
  simp only [key, opR, spEv, tEv_eq, sNatMul_toReal, Fin.sum_univ_three]
  have e1 : invMon u v (k + 1) a b = nrm * invMon u v k a b := by simp only [invMon]; ring
  rw [e1]
  have s1 := shift_k (u := u) (v := v) (k - 1) a b
  have s2 := shift_a (u := u) (v := v) (k - 1) a b
  have s3 := shift_b (u := u) (v := v) (k - 1) a b
  have s4 := shift_k (u := u) (v := v) k a b
  have s5 := shift_a (u := u) (v := v) k a b
  have s6 := shift_b (u := u) (v := v) k a b
  simp only [SNat.toReal_p, SNat.toReal_m, C_mul, map_neg, map_natCast, pow_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, map_ofNat, C_add, pow_zero, one_mul]
  rw [hN] at s1 s4 ⊢
  rw [hU] at s2 s5
  rw [hV] at s3 s6
  linear_combination (C c.toReal * C (η ^ j)) * (
    (4 * k) * s1 + (4 * k) * s2 + (4 * k) * s3 - 8 * s4 - 4 * s5 - 4 * s6 +
    (a * ((a - 1 : ℕ) : MP) * invMon u v k (a - 1 - 1) b) * h1 +
    (b * ((b - 1 : ℕ) : MP) * invMon u v k a (b - 1 - 1)) * h2 +
    (2 * a * b * invMon u v k (a - 1) (b - 1)) * h3)

lemma applyOp_spec {op : Term → SP} {F : MP → MP} (h0 : F 0 = 0)
    (hadd : ∀ P Q, F (P + Q) = F P + F Q)
    (ht : ∀ t, F (tEv nrm (lin u) (lin v) (C η : MP) t) =
      spEv nrm (lin u) (lin v) (C η : MP) (op t)) (P : P4) :
    F (p4Ev nrm (lin u) (lin v) (C η : MP) P) =
      p4Ev nrm (lin u) (lin v) (C η : MP) (applyOp op P) := by
  have hS : ∀ S : SP, F (spEv nrm (lin u) (lin v) (C η : MP) S) =
      spEv nrm (lin u) (lin v) (C η : MP) (bindSP op S) := by
    intro S
    induction S with
    | nil => simpa [spEv, bindSP] using h0
    | cons t ts ih => rw [spEv, hadd, ht, ih, bindSP, spEv_append]
  rw [applyOp, p4Ev_insSP, p4Ev_nil, add_zero, ← hS, spEv_toSP]

/-- **Exact Fourier operator on kernels.** -/
theorem fT_p4Ev (hu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1)
    (hv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1)
    (huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = η) (P : P4) :
    fT (p4Ev nrm (lin u) (lin v) (C η : MP) P) =
      p4Ev nrm (lin u) (lin v) (C η : MP) (hat4 P) := by
  have hA := applyOp_spec (dirOp_zero u) (dirOp_add u) (opA_spec hu huv)
  have hB := applyOp_spec (dirOp_zero v) (dirOp_add v) (opB_spec hv huv)
  have hR := applyOp_spec lapOp_zero lapOp_add (opR_spec hu hv huv)
  have h1 : ∀ r : P1, fT (evL cEv (C η : MP) r) = evL cEv (C η : MP) r := by
    intro r
    have hc : evL cEv (C η : MP) r = C (evL cEv η r) := by
      induction r with
      | nil => simp [evL]
      | cons x xs ih => simp [evL, ih, cEv, algebraMap_eq]
    have h01 : fT (1 : MP) = 1 := by
      have := fT_monomial 0
      simpa [hMon, hP] using this
    rw [hc, ← mul_one (C _), fT_C_mul, h01]
  have h2 : ∀ r : P2, fT (evL (evL cEv (C η : MP)) (lin v) r) =
      p4Ev nrm (lin u) (lin v) (C η : MP) (hat2 r) := by
    intro r
    induction r with
    | nil => simp [evL, hat2, p4Ev_nil]
    | cons x xs ih =>
      rw [evL, map_add, fT_lin_mul, ih, h1, hB, hat2, p4Ev_add]
      simp [p4Ev, evL]
  have h3 : ∀ r : P3, fT (evL (evL (evL cEv (C η : MP)) (lin v)) (lin u) r) =
      p4Ev nrm (lin u) (lin v) (C η : MP) (hat3 r) := by
    intro r
    induction r with
    | nil => simp [evL, hat3, p4Ev_nil]
    | cons x xs ih => rw [evL, map_add, fT_lin_mul, ih, h2, hA, hat3, p4Ev_add]
  induction P with
  | nil => simp [hat4, p4Ev_nil]
  | cons x xs ih =>
    rw [show p4Ev nrm (lin u) (lin v) (C η : MP) (x :: xs) =
      evL (evL (evL cEv (C η : MP)) (lin v)) (lin u) x +
        nrm * p4Ev nrm (lin u) (lin v) (C η : MP) xs from rfl,
      map_add, fT_nrm_mul, ih, h3, hR, hat4, p4Ev_add]

/-! ## Fourier transform of a kernel -/

/-- Rescale a term of even spatial degree `2 K` by `(-ad)^K (4 an)^(M - K)`. -/
def scaleTerm (an ad M : ℕ) (t : Term) : Term :=
  let K := (2 * t.2.1 + t.2.2.1 + t.2.2.2.1) / 2
  let q := ad ^ K * (4 * an) ^ (M - K)
  (sNatMul (if K % 2 = 0 then .p q else .m q) t.1, t.2)

/-- Even spatial degree, at most `2 M`. -/
def termDegOK (M : ℕ) (t : Term) : Bool :=
  let d := 2 * t.2.1 + t.2.2.1 + t.2.2.2.1
  Nat.beq (d % 2) 0 && Nat.ble (d / 2) M

/-- All terms satisfy a Boolean predicate. -/
def allSP (p : Term → Bool) : SP → Bool
  | [] => true
  | t :: ts => if p t then allSP p ts else false

/-- Numerator of the exact Fourier transform (over the denominator `(4 an)^M`). -/
def kernelHat (an ad M : ℕ) (Q : P4) : P4 :=
  hat4 (insSP (mapSP (scaleTerm an ad M) (toSP Q)) [])

/-- A polynomial times a Gaussian, on coordinates. -/
noncomputable def gaussPoly (P : MP) (a : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  eval x P * Real.exp (-a * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))

lemma aeval_eq_eval' (y : Fin 3 → ℝ) (P : MP) : (aeval y : MP →ₐ[ℝ] ℝ) P = eval y P := by
  rw [aeval_def, eval, eval₂_eq', coe_eval₂Hom, eval₂_eq']
  rfl

/-- Fourier transform of a homogeneous polynomial of degree `2 K` times a Gaussian. -/
lemma poissonPair_homogeneous {a : ℝ} (ha : 0 < a) {P : MP} {K : ℕ}
    (hP : P.IsHomogeneous (2 * K)) :
    PoissonPair (gaussPoly P a) (fun ξ => Real.sqrt (π / a) ^ 3 * ((-1 / (4 * a)) ^ K *
      gaussPoly (fT P) 1 (fun i => π / Real.sqrt a * ξ i))) := by
  have hmon : ∀ m ∈ P.support, PoissonPair (gaussPoly (monomial m 1) a)
      (fun ξ => Real.sqrt (π / a) ^ 3 * ((-1 / (4 * a)) ^ K *
        gaussPoly (hMon m) 1 (fun i => π / Real.sqrt a * ξ i))) := by
    intro m hm
    have hdeg : m 0 + m 1 + m 2 = 2 * K := by
      have h1 := hP (mem_support_iff.mp hm)
      rw [Finsupp.weight_apply] at h1
      simpa [Finsupp.sum_fintype, Fin.sum_univ_three] using h1
    have h := poissonPair_monomial ha m K hdeg
    convert h using 1
    · ext x
      simp only [gaussPoly, eval_monomial, one_mul, gaussMon_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
      ring
    · ext ξ
      have he : ∀ (y : Fin 3 → ℝ) (j : Fin 3) (p : Polynomial ℝ),
          eval y (Polynomial.aeval (X j : MP) p) = p.eval (y j) := by
        intro y j p
        have h1 := Polynomial.aeval_algHom_apply (aeval y : MP →ₐ[ℝ] ℝ) (X j) p
        rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h1
        rw [h1, aeval_eq_eval']
      simp only [gaussPoly, hMon, map_mul, he, polyGauss]
      rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
      ring
  have hsum := PoissonPair.sum P.support fun m hm => (hmon m hm).const_mul (P.coeff m)
  have hPs : P = ∑ m ∈ P.support, C (P.coeff m) * monomial m 1 := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C_mul_monomial, mul_one]
  convert hsum using 1
  · ext x
    conv_lhs => rw [hPs]
    simp only [gaussPoly, map_sum, Finset.sum_mul, map_mul, eval_C, mul_assoc]
  · ext ξ
    conv_lhs => rw [hPs]
    simp only [gaussPoly, map_sum, fT_C_mul, fT_monomial, Finset.sum_mul, map_mul, eval_C,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

lemma isHomogeneous_nrm : nrm.IsHomogeneous 2 := by
  have h : ∀ i, (X i ^ 2 : MP).IsHomogeneous 2 := fun i => by
    simpa using (isHomogeneous_X ℝ i).pow 2
  exact ((h 0).add (h 1)).add (h 2)

lemma isHomogeneous_lin (w : Fin 3 → ℝ) : (lin w).IsHomogeneous 1 := by
  have h : ∀ i, (C (w i) * X i : MP).IsHomogeneous 1 := fun i => by
    simpa using (isHomogeneous_C (Fin 3) (w i)).mul (isHomogeneous_X ℝ i)
  exact ((h 0).add (h 1)).add (h 2)

lemma isHomogeneous_tEv (t : Term) :
    (tEv nrm (lin u) (lin v) (C η : MP) t).IsHomogeneous
      (2 * t.2.1 + t.2.2.1 + t.2.2.2.1) := by
  rw [tEv_eq, invMon]
  have h := (isHomogeneous_C (Fin 3) (t.1.toReal * η ^ t.2.2.2.2)).mul
    (((isHomogeneous_nrm.pow t.2.1).mul ((isHomogeneous_lin u).pow t.2.2.1)).mul
      ((isHomogeneous_lin v).pow t.2.2.2.1))
  convert h using 1
  ring

/-- Value of the kernel polynomial `Q` at coordinates `x`, for axes `u`, `v` with `⟪u,v⟫ = η`. -/
noncomputable def kernelVal (Q : P4) (u v : Fin 3 → ℝ) (η : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  p4Ev (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) (u 0 * x 0 + u 1 * x 1 + u 2 * x 2)
    (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) η Q

lemma eval_p4Ev (Q : P4) (x : Fin 3 → ℝ) :
    eval x (p4Ev nrm (lin u) (lin v) (C η : MP) Q) = kernelVal Q u v η x := by
  have h := p4Ev_algHom nrm (lin u) (lin v) (C η : MP) (aeval x : MP →ₐ[ℝ] ℝ) Q
  simp only [aeval_eq_eval'] at h
  rw [h, kernelVal]
  simp [nrm, lin]

/-- **Fourier transform of an invariant kernel.** With `a = an/ad`, the Fourier transform of
`x ↦ Q(‖x‖²,⟨x,u⟩,⟨x,v⟩,η) exp(-a‖x‖²)` is
`ξ ↦ √(π/a)³ (4 an)^(-M) Q̂(‖w‖²,⟨w,u⟩,⟨w,v⟩,η) exp(-‖w‖²)` at `w = (π/√a) ξ`, where
`Q̂ = kernelHat an ad M Q`. -/
theorem poissonPair_kernel {an ad M : ℕ} (han : 0 < an) (had : 0 < ad)
    (hu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1)
    (hv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1)
    (huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = η) (Q : P4)
    (hQ : allSP (termDegOK M) (toSP Q) = true) :
    PoissonPair
      (fun x => kernelVal Q u v η x *
        Real.exp (-((an : ℝ) / ad) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)))
      (fun ξ => Real.sqrt (π / ((an : ℝ) / ad)) ^ 3 / (4 * (an : ℝ)) ^ M *
        (kernelVal (kernelHat an ad M Q) u v η (fun i => π / Real.sqrt ((an : ℝ) / ad) * ξ i) *
          Real.exp (-1 * ((π / Real.sqrt ((an : ℝ) / ad) * ξ 0) ^ 2 +
            (π / Real.sqrt ((an : ℝ) / ad) * ξ 1) ^ 2 +
            (π / Real.sqrt ((an : ℝ) / ad) * ξ 2) ^ 2)))) := by
  have han' : (0 : ℝ) < an := Nat.cast_pos.mpr han
  have had' : (0 : ℝ) < ad := Nat.cast_pos.mpr had
  set a : ℝ := (an : ℝ) / ad with ha_def
  have ha : 0 < a := div_pos han' had'
  set S := toSP Q with hS
  have hind : ∀ S : SP, allSP (termDegOK M) S = true →
      PoissonPair (gaussPoly (spEv nrm (lin u) (lin v) (C η : MP) S) a)
        (fun ξ => Real.sqrt (π / a) ^ 3 / (4 * (an : ℝ)) ^ M *
          gaussPoly (fT (spEv nrm (lin u) (lin v) (C η : MP) (mapSP (scaleTerm an ad M) S))) 1
            (fun i => π / Real.sqrt a * ξ i)) := by
    intro S
    induction S with
    | nil =>
      intro _
      convert PoissonPair.zero using 1 <;> ext x <;> simp [gaussPoly, spEv, mapSP]
    | cons t ts ih =>
      intro h
      simp only [allSP, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := ih h.2
      have ht := h.1
      simp only [termDegOK, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at ht
      set K := (2 * t.2.1 + t.2.2.1 + t.2.2.2.1) / 2 with hK
      have hKdeg : 2 * t.2.1 + t.2.2.1 + t.2.2.2.1 = 2 * K := by omega
      have hom := isHomogeneous_tEv (u := u) (v := v) (η := η) t
      rw [hKdeg] at hom
      have h2 := poissonPair_homogeneous ha hom
      have hsc : tEv nrm (lin u) (lin v) (C η : MP) (scaleTerm an ad M t) =
          C ((-1 / (4 * a)) ^ K * (4 * (an : ℝ)) ^ M) * tEv nrm (lin u) (lin v) (C η : MP) t := by
        have hc : (if K % 2 = 0 then SNat.p (ad ^ K * (4 * an) ^ (M - K))
            else SNat.m (ad ^ K * (4 * an) ^ (M - K))).toReal =
            (-1 / (4 * a)) ^ K * (4 * (an : ℝ)) ^ M := by
          have e1 : (-1 / (4 * a)) ^ K * (4 * (an : ℝ)) ^ M =
              (-1) ^ K * ((ad : ℝ) ^ K * (4 * (an : ℝ)) ^ (M - K)) := by
            have e2 : (4 * (an : ℝ)) ^ M = (4 * (an : ℝ)) ^ K * (4 * (an : ℝ)) ^ (M - K) := by
              rw [← pow_add]; congr 1; omega
            have e3 : -1 / (4 * a) * (4 * (an : ℝ)) = -1 * ad := by
              rw [ha_def]
              field_simp
            rw [e2, ← mul_assoc, ← mul_pow, e3, mul_pow, mul_assoc]
          rw [e1]
          by_cases hp : K % 2 = 0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), (Nat.even_iff.mpr hp).neg_one_pow,
              SNat.toReal_p]
            push_cast; ring
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
              (Nat.odd_iff.mpr (by omega) : Odd K).neg_one_pow, SNat.toReal_m]
            push_cast; ring
        have hst : scaleTerm an ad M t = (sNatMul (if K % 2 = 0 then
            SNat.p (ad ^ K * (4 * an) ^ (M - K)) else SNat.m (ad ^ K * (4 * an) ^ (M - K))) t.1,
            t.2) := rfl
        rw [hst, tEv, cEv_mul, tEv]
        simp only [cEv, hc, algebraMap_eq]
        ring
      convert h2.add h1 using 1
      · ext x
        simp only [gaussPoly, spEv, map_add]
        ring
      · ext ξ
        have h4 : (4 * (an : ℝ)) ^ M ≠ 0 := by positivity
        have h5 : ∀ y : Fin 3 → ℝ,
            eval y (fT (tEv nrm (lin u) (lin v) (C η : MP) (scaleTerm an ad M t))) =
              (-1 / (4 * a)) ^ K * (4 * (an : ℝ)) ^ M *
                eval y (fT (tEv nrm (lin u) (lin v) (C η : MP) t)) := by
          intro y
          rw [hsc, fT_C_mul, map_mul, eval_C]
        simp only [gaussPoly, spEv, mapSP, map_add, h5]
        generalize (-1 / (4 * a)) ^ K = q
        field_simp
  have h := hind S hQ
  rw [hS, spEv_toSP] at h
  have hhat : fT (spEv nrm (lin u) (lin v) (C η : MP) (mapSP (scaleTerm an ad M) (toSP Q))) =
      p4Ev nrm (lin u) (lin v) (C η : MP) (kernelHat an ad M Q) := by
    rw [kernelHat, ← fT_p4Ev hu hv huv, p4Ev_insSP, p4Ev_nil, add_zero]
  rw [hhat] at h
  unfold gaussPoly at h
  simp only [eval_p4Ev] at h
  exact h

end Action

end CongruentCylinders
