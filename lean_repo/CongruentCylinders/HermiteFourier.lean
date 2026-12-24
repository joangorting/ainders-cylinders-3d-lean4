/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries

/-!
# One-dimensional Fourier transforms of polynomial-times-Gaussian functions

`hP n` is `(-1)^n` times the physicists' Hermite polynomial `H_n`. For every `b > 0`, the Fourier
transform of `t ↦ t^n exp(-b t²)` is
`ξ ↦ √(π/b) (i/(2√b))^n hP_n(π ξ/√b) exp(-(π ξ/√b)²)` (`fourier_gaussMon`), and Poisson summation
holds over every lattice `L ℤ` (`poisson_gaussMon`).
-/

@[expose] public section

namespace CongruentCylinders

open Real Complex MeasureTheory Filter
open scoped FourierTransform

/-- Signed Hermite polynomials: `hP 0 = 1`, `hP (n+1) = hP n ' - 2 X hP n`. -/
noncomputable def hP : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => Polynomial.derivative (hP n) - 2 * Polynomial.X * hP n

/-- A real polynomial times the Gaussian `exp(-c x²)`. -/
noncomputable def polyGauss (p : Polynomial ℝ) (c x : ℝ) : ℝ :=
  p.eval x * Real.exp (-c * x ^ 2)

lemma pow_mul_exp_neg_le (k : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |x| ^ k * Real.exp (-a * x ^ 2) ≤ (1 + (Nat.factorial k : ℝ) / a ^ k) := by
  have hu : 0 ≤ a * x ^ 2 := by positivity
  have hexp : (a * x ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (a * x ^ 2) :=
    Real.pow_div_factorial_le_exp (a * x ^ 2) hu k
  have hpos : (0 : ℝ) < Real.exp (a * x ^ 2) := Real.exp_pos _
  have h1 : |x| ^ (2 * k) * Real.exp (-a * x ^ 2) ≤ (Nat.factorial k : ℝ) / a ^ k := by
    rw [pow_mul, sq_abs, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h2 : (x ^ 2) ^ k * a ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (a * x ^ 2) := by
      have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
      have hmul := (div_le_iff₀ hfac).mp hexp
      calc (x ^ 2) ^ k * a ^ k = (a * x ^ 2) ^ k := by rw [mul_pow, mul_comm]
        _ ≤ Real.exp (a * x ^ 2) * (Nat.factorial k : ℝ) := hmul
        _ = (Nat.factorial k : ℝ) * Real.exp (a * x ^ 2) := mul_comm _ _
    have ha_k : (0 : ℝ) < a ^ k := pow_pos ha k
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_k]
    exact h2
  have h0 : Real.exp (-a * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hle : |x| ^ k ≤ 1 + |x| ^ (2 * k) := by
    by_cases hx : |x| ≤ 1
    · have : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      linarith [pow_nonneg (abs_nonneg x) (2 * k)]
    · have hx' : 1 < |x| := lt_of_not_ge hx
      have : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx'.le (by omega)
      linarith
  have he : 0 ≤ Real.exp (-a * x ^ 2) := (Real.exp_pos _).le
  nlinarith

lemma polyGauss_bounded (p : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, ∀ x : ℝ, |polyGauss p c x| ≤ M := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨M₁, h₁⟩ := hp
    obtain ⟨M₂, h₂⟩ := hq
    refine ⟨M₁ + M₂, fun x => ?_⟩
    have : polyGauss (p + q) c x = polyGauss p c x + polyGauss q c x := by
      simp [polyGauss, add_mul]
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))
  | monomial n r =>
    refine ⟨|r| * (1 + (Nat.factorial n : ℝ) / c ^ n), fun x => ?_⟩
    rw [polyGauss, Polynomial.eval_monomial, abs_mul, abs_mul, abs_pow, Real.abs_exp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le n hc x) (abs_nonneg r)

/-- Quadratic decay of polynomial-times-Gaussian functions. -/
lemma polyGauss_decay (p : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |polyGauss p c x| ≤ M * (1 + x ^ 2)⁻¹ := by
  obtain ⟨M, hM⟩ := polyGauss_bounded ((1 + Polynomial.X ^ 2) * p) hc
  refine ⟨|M| + 1, by positivity, fun x => ?_⟩
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h1]
  have h2 := hM x
  have h3 : polyGauss ((1 + Polynomial.X ^ 2) * p) c x = polyGauss p c x * (1 + x ^ 2) := by
    simp [polyGauss]; ring
  rw [h3, abs_mul, abs_of_pos h1] at h2
  linarith [le_abs_self M]

lemma continuous_polyGauss (p : Polynomial ℝ) (c : ℝ) : Continuous (polyGauss p c) := by
  unfold polyGauss
  exact p.continuous.mul (by fun_prop)

lemma integrable_polyGauss (p : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (polyGauss p c) := by
  obtain ⟨M, _, hM⟩ := polyGauss_decay p hc
  exact (integrable_inv_one_add_sq.const_mul M).mono' (continuous_polyGauss p c).aestronglyMeasurable
    (Filter.Eventually.of_forall hM)

lemma polyGauss_scale_isBigO (p : Polynomial ℝ) {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    (fun t : ℝ => ((polyGauss p c (a * t) : ℝ) : ℂ)) =O[cocompact ℝ]
      (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
  obtain ⟨M, hM0, hM⟩ := polyGauss_decay p hc
  rw [Asymptotics.isBigO_iff]
  refine ⟨M / a ^ 2, ?_⟩
  have hmem : {t : ℝ | t ≠ 0} ∈ cocompact ℝ := by
    rw [mem_cocompact]
    exact ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun x hx h0 => hx (by simp [h0])⟩
  filter_upwards [hmem] with t ht
  have ht2 : 0 < t ^ 2 := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
    show |t| ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ by rw [Real.rpow_neg (abs_nonneg t)]; norm_cast; rw [sq_abs]]
  calc |polyGauss p c (a * t)| ≤ M * (1 + (a * t) ^ 2)⁻¹ := hM _
    _ ≤ M * ((a * t) ^ 2)⁻¹ := by
        gcongr
        linarith
    _ = M / a ^ 2 * (t ^ 2)⁻¹ := by rw [mul_pow]; field_simp

lemma summable_inv_one_add_sq_shift {L : ℝ} (hL : 0 < L) (y : ℝ) :
    Summable fun n : ℤ => (1 + (y + L * n) ^ 2)⁻¹ := by
  have hz : Summable fun n : ℤ => (1 : ℝ) / (n : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  have hK : (0 : ℝ) < 2 * (1 + y ^ 2) / L ^ 2 + 2 := by positivity
  refine Summable.of_norm_bounded_eventually (hz.mul_left (2 * (1 + y ^ 2) / L ^ 2 + 2)) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by simpa using hn
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  have hD : 0 < 1 + (y + L * n) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hD.le), inv_le_iff_one_le_mul₀ hD]
  have h1 : (L * n) ^ 2 ≤ 2 * (1 + y ^ 2) * (1 + (y + L * n) ^ 2) := by
    nlinarith [sq_nonneg (y + L * n + y), sq_nonneg (y * (y + L * n))]
  have h2 : (n : ℝ) ^ 2 ≤ 2 * (1 + y ^ 2) / L ^ 2 * (1 + (y + L * n) ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [h1, mul_pow L (n : ℝ) 2]
  rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hn2]
  nlinarith

lemma summable_polyGauss_shift (p : Polynomial ℝ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (y : ℝ) :
    Summable fun n : ℤ => ‖polyGauss p c (y + L * n)‖ := by
  obtain ⟨M, _, hM⟩ := polyGauss_decay p hc
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hM _)
    ((summable_inv_one_add_sq_shift hL y).mul_left M)

/-- The monomial Gaussian `t^n exp(-b t²)`. -/
noncomputable def gaussMon (b : ℝ) (n : ℕ) (t : ℝ) : ℝ := polyGauss (Polynomial.X ^ n) b t

lemma gaussMon_eq (b : ℝ) (n : ℕ) (t : ℝ) : gaussMon b n t = t ^ n * Real.exp (-b * t ^ 2) := by
  simp [gaussMon, polyGauss]

lemma hasDerivAt_hP_gauss (n : ℕ) (x : ℝ) :
    HasDerivAt (polyGauss (hP n) 1) (polyGauss (hP (n + 1)) 1 x) x := by
  have h1 := (hP n).hasDerivAt x
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-1 * t ^ 2))
      (Real.exp (-1 * x ^ 2) * (-1 * (2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (-1 : ℝ)).exp
    simpa using this
  refine (h1.mul h2).congr_deriv ?_
  simp only [polyGauss, hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  ring

/-- **1D Fourier transform of a monomial times a Gaussian.** -/
theorem fourier_gaussMon {b : ℝ} (hb : 0 < b) (n : ℕ) :
    𝓕 (fun t : ℝ => (gaussMon b n t : ℂ)) = fun ξ : ℝ =>
      (Real.sqrt (π / b) : ℂ) * (I / (2 * Real.sqrt b)) ^ n *
        (polyGauss (hP n) 1 (π / Real.sqrt b * ξ) : ℂ) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsb' : (Real.sqrt b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsb.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint : ∀ m, Integrable fun t : ℝ => (gaussMon b m t : ℂ) := fun m =>
    (integrable_polyGauss _ hb).ofReal
  induction n with
  | zero =>
    ext ξ
    have hg := congr_fun (fourier_gaussian_pi (b := ((b / π : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity)) ξ
    have e1 : (fun t : ℝ => (gaussMon b 0 t : ℂ)) =
        fun x : ℝ => Complex.exp (-π * ((b / π : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
      ext t
      rw [gaussMon_eq, pow_zero, one_mul, Complex.ofReal_exp]
      congr 1
      push_cast
      field_simp
    have e2 : (1 : ℂ) / ((b / π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (π / b) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        show π / b = (b / π)⁻¹ by rw [inv_div], Real.sqrt_inv]
      push_cast
      rw [one_div]
    rw [e1, hg, e2, pow_zero, mul_one]
    congr 1
    simp only [polyGauss, hP, Polynomial.eval_one, one_mul, Complex.ofReal_exp]
    congr 1
    have hs : (Real.sqrt b : ℂ) ^ 2 = b := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hb.le]
    have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    push_cast
    rw [mul_pow, div_pow, hs]
    field_simp
  | succ n ih =>
    ext ξ
    have hxf : Integrable fun x : ℝ => x • (gaussMon b n x : ℂ) := by
      refine (hint (n + 1)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [gaussMon_eq, Complex.real_smul]
      push_cast; ring
    have hd := congr_fun (Real.deriv_fourier (hint n) hxf) ξ
    have e1 : (fun x : ℝ => (-2 * π * I * x) • (gaussMon b n x : ℂ)) =
        fun x : ℝ => (-2 * π * I) • (gaussMon b (n + 1) x : ℂ) := by
      ext x
      simp only [gaussMon_eq, smul_eq_mul]
      push_cast; ring
    have e2 : 𝓕 (fun x : ℝ => (-2 * π * I) • (gaussMon b (n + 1) x : ℂ)) ξ =
        (-2 * π * I) * 𝓕 (fun x : ℝ => (gaussMon b (n + 1) x : ℂ)) ξ := by
      simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; ext x; ring
    have hder : HasDerivAt (fun ξ : ℝ => (polyGauss (hP n) 1 (π / Real.sqrt b * ξ) : ℂ))
        ((polyGauss (hP (n + 1)) 1 (π / Real.sqrt b * ξ) * (π / Real.sqrt b) : ℝ) : ℂ) ξ := by
      have ha : HasDerivAt (fun t : ℝ => π / Real.sqrt b * t) (π / Real.sqrt b) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (π / Real.sqrt b)
      exact ((hasDerivAt_hP_gauss n _).comp ξ ha).ofReal_comp
    rw [e1, e2, ih, (hder.const_mul _).deriv] at hd
    have hne : (-2 * π * I : ℂ) ≠ 0 := by simp [hpi]
    refine mul_left_cancel₀ hne (hd.symm.trans ?_)
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination ((Real.sqrt (π / b) : ℂ) * (polyGauss (hP (n + 1)) 1 (π * ξ / Real.sqrt b) : ℂ)) *
      Complex.I_sq

/-- Dual side of the 1D Poisson summation formula, as a complex function of the frequency. -/
noncomputable def gaussMonHat (b : ℝ) (n : ℕ) (ξ : ℝ) : ℂ :=
  (Real.sqrt (π / b) : ℂ) * (I / (2 * Real.sqrt b)) ^ n *
    (polyGauss (hP n) 1 (π / Real.sqrt b * ξ) : ℂ)

lemma summable_gaussMon_shift {b L : ℝ} (hb : 0 < b) (hL : 0 < L) (n : ℕ) (y : ℝ) :
    Summable fun k : ℤ => ‖(gaussMon b n (y + L * k) : ℂ)‖ := by
  simp_rw [Complex.norm_real]
  exact summable_polyGauss_shift _ hb hL y

/-- The unit character `exp(2π i m y / L)`. -/
noncomputable def chr (L y : ℝ) (m : ℤ) : ℂ := Complex.exp ((2 * π * m * y / L : ℝ) * I)

lemma norm_chr (L y : ℝ) (m : ℤ) : ‖chr L y m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma summable_gaussMonHat {b L : ℝ} (hb : 0 < b) (hL : 0 < L) (n : ℕ) (y : ℝ) :
    Summable fun m : ℤ => ‖gaussMonHat b n (m / L) * chr L y m‖ := by
  have hs : 0 < π / Real.sqrt b / L := by positivity
  have h := (summable_polyGauss_shift (hP n) one_pos hs 0).mul_left
    ‖(Real.sqrt (π / b) : ℂ) * (I / (2 * Real.sqrt b)) ^ n‖
  refine h.congr fun m => ?_
  rw [norm_mul (gaussMonHat b n (m / L)), norm_chr, mul_one, gaussMonHat,
    norm_mul _ ((polyGauss (hP n) 1 _ : ℝ) : ℂ), Complex.norm_real]
  congr 3
  ring

/-- **1D Poisson summation** for `t^n exp(-b t²)` over `L ℤ`. -/
theorem poisson_gaussMon {b L : ℝ} (hb : 0 < b) (hL : 0 < L) (n : ℕ) (y : ℝ) :
    ∑' k : ℤ, (gaussMon b n (y + L * k) : ℂ) =
      ((1 / L : ℝ) : ℂ) * ∑' m : ℤ, gaussMonHat b n (m / L) * chr L y m := by
  let g : ℝ → ℂ := fun t => (gaussMon b n (L * t) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp ((continuous_polyGauss _ b).comp (by fun_prop))
  have hFg : 𝓕 g = fun ξ : ℝ => ((1 / L : ℝ) : ℂ) * gaussMonHat b n (ξ / L) := by
    ext ξ
    have h0 := congr_fun (fourier_gaussMon hb n) (ξ / L)
    rw [show gaussMonHat b n (ξ / L) = _ from h0.symm]
    change 𝓕 (fun t : ℝ => (gaussMon b n (L * t) : ℂ)) ξ = _
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    have hsub : (fun t : ℝ => Complex.exp (↑(-2 * π * t * ξ) * I) * (gaussMon b n (L * t) : ℂ)) =
        fun t : ℝ => (fun u : ℝ => Complex.exp (↑(-2 * π * u * (ξ / L)) * I) *
          (gaussMon b n u : ℂ)) (L * t) := by
      ext t; congr 3; field_simp [ne_of_gt hL]
    rw [hsub, Measure.integral_comp_mul_left (fun u : ℝ =>
      Complex.exp (↑(-2 * π * u * (ξ / L)) * I) * (gaussMon b n u : ℂ)) L,
      abs_of_pos (inv_pos.mpr hL), Complex.real_smul, one_div]
  have hFg_bigO : (𝓕 g) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
    rw [hFg]
    have hs : 0 < π / Real.sqrt b / L := by positivity
    have h := (polyGauss_scale_isBigO (hP n) one_pos hs).const_mul_left
      (((1 / L : ℝ) : ℂ) * ((Real.sqrt (π / b) : ℂ) * (I / (2 * Real.sqrt b)) ^ n))
    refine h.congr_left fun ξ => ?_
    rw [gaussMonHat, show π / Real.sqrt b / L * ξ = π / Real.sqrt b * (ξ / L) by ring]
    ring
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont one_lt_two
    (polyGauss_scale_isBigO _ hb hL) hFg_bigO (y / L)
  have hLHS : (∑' k : ℤ, g (y / L + k)) = ∑' k : ℤ, (gaussMon b n (y + L * k) : ℂ) := by
    congr 1; ext k; dsimp only [g]; congr 2; field_simp [ne_of_gt hL]
  rw [hLHS] at hpois
  rw [hpois, hFg, ← tsum_mul_left]
  congr 1; ext m
  rw [fourier_coe_apply, mul_assoc]
  congr 2
  rw [chr]
  congr 1
  push_cast
  ring

end CongruentCylinders
