/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CongruentCylinders.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Geometry of freely rotating finite flat-ended 3D circular cylinders

* `volume_CylRot`: the volume of `CylRot h x u` is `π * h / 4`.
* `farFieldChart_of_norm_sq`: Gram-matrix positivity for any configuration with `‖x‖² ≥ R₂`.
* `bisector_shell_reduction`: exact algebraic reduction of any interior-disjoint configuration
  in the compact contact shell `‖x‖² ≤ 1 + h²` to the singularity-free orthonormal bisector
  domain `[0, ∞)³ × [0, 107/256]` up to the `D₄` sign/swap symmetries of `(p₁, p₂, η)`.
-/

@[expose] public section

namespace CongruentCylinders

open Real MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- The axis-aligned cylinder of diameter `1` and height `h` centred at the origin. -/
def CylAxis (h : ℝ) : Set E :=
  {x : E | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ h / 2}

/-- The third standard basis vector. -/
noncomputable def e3 : E := EuclideanSpace.single 2 1

lemma norm_e3 : ‖e3‖ = 1 := by simp [e3]

lemma norm_sq_coords (x : E) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma inner_coords (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

lemma CylAxis_eq_CylRot (h : ℝ) : CylAxis h = CylRot h 0 e3 := by
  ext y
  simp only [CylAxis, CylRot, Set.mem_ofPred_eq, sub_zero]
  have h1 : ⟪y, e3⟫ = y 2 := by
    rw [inner_coords]; simp [e3]
  have h2 : ‖y‖ ^ 2 - ⟪y, e3⟫ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
    rw [norm_sq_coords, h1]; ring
  rw [h2, h1]

lemma isClosed_CylAxis (h : ℝ) : IsClosed (CylAxis h) := by
  have h1 : Continuous fun x : E => (x 0) ^ 2 + (x 1) ^ 2 := by fun_prop
  have h2 : Continuous fun x : E => |x 2| := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

lemma volume_slab (h : ℝ) :
    volume {x : E | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ h} = ENNReal.ofReal (π * h / 2) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let split21 : E → E2 × ℝ := fun x => (!₂[x 0, x 1], x 2)
  have hmp_split : MeasurePreserving split21 volume volume := by
    have mp_E3 : MeasurePreserving (WithLp.ofLp : E → (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have mp_E2_inv : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have mp_last : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
        volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
    have mp_swap : MeasurePreserving
        (MeasurableEquiv.prodComm : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have mp_prod : MeasurePreserving
        (fun p : (Fin 2 → ℝ) × ℝ => (WithLp.toLp 2 p.1, p.2)) volume volume :=
      mp_E2_inv.prod (MeasurePreserving.id volume)
    have hcomp := ((mp_prod.comp mp_swap).comp mp_last).comp mp_E3
    refine hcomp.congr (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    ext i
    · fin_cases i <;> rfl
    · rfl
  have hM_pre : {x : E | (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 4 ∧ |x 2| ≤ h} =
      split21 ⁻¹' (Metric.closedBall (0 : E2) (1 / 2) ×ˢ Set.Icc (-h) h) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall,
      dist_zero_right, Set.mem_Icc, split21]
    have hnorm2 : ‖(!₂[x 0, x 1] : E2)‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [abs_le]
    refine and_congr_left fun _ => ?_
    have hnn : 0 ≤ ‖(!₂[x 0, x 1] : E2)‖ := norm_nonneg _
    constructor <;> intro <;> nlinarith
  have hm_prod : MeasurableSet (Metric.closedBall (0 : E2) (1 / 2) ×ˢ Set.Icc (-h) h) :=
    Metric.isClosed_closedBall.measurableSet.prod measurableSet_Icc
  rw [hM_pre, hmp_split.measure_preimage hm_prod.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, EuclideanSpace.volume_closedBall, Real.volume_Icc]
  simp only [Fintype.card_fin]
  have hgam2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by ring, Real.Gamma_add_one (by norm_num), Real.Gamma_one]
    ring
  have hsqrt2 : (Real.sqrt π) ^ 2 = π := Real.sq_sqrt (le_of_lt Real.pi_pos)
  rw [Nat.cast_ofNat, hgam2, div_one, hsqrt2]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma volume_CylAxis (h : ℝ) : volume (CylAxis h) = ENNReal.ofReal (π * h / 4) := by
  have h1 := volume_slab (h / 2)
  change volume (CylAxis h) = ENNReal.ofReal (π * (h / 2) / 2) at h1
  rw [h1]; congr 1; ring

/-- Any two unit vectors are related by a linear isometry of `ℝ³`. -/
lemma exists_isometry_e3 {u : E} (hu : ‖u‖ = 1) : ∃ R : E ≃ₗᵢ[ℝ] E, R e3 = u :=
  ⟨(ℝ ∙ (e3 - u))ᗮ.reflection, Submodule.reflection_sub (by rw [norm_e3, hu])⟩

lemma CylRot_neg_axis (h : ℝ) (x u : E) : CylRot h x (-u) = CylRot h x u := by
  ext y
  simp only [CylRot, Set.mem_ofPred_eq, inner_neg_right, neg_sq, abs_neg]

lemma CylRot_image_isometry (h : ℝ) (x u : E) (R : E ≃ₗᵢ[ℝ] E) :
    R '' CylRot h x u = CylRot h (R x) (R u) := by
  ext y
  simp only [Set.mem_image, CylRot, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    rw [← map_sub, R.norm_map, R.inner_map_map]
    exact ⟨hz1, hz2⟩
  · intro ⟨hy1, hy2⟩
    refine ⟨R.symm y, ⟨?_, ?_⟩, R.apply_symm_apply y⟩
    · have hsub : R (R.symm y - x) = y - R x := by rw [map_sub, R.apply_symm_apply]
      rw [← R.norm_map, ← R.inner_map_map, hsub]
      exact hy1
    · have hsub : R (R.symm y - x) = y - R x := by rw [map_sub, R.apply_symm_apply]
      rw [← R.inner_map_map, hsub]
      exact hy2

lemma CylRot_image_add (h : ℝ) (a x u : E) :
    (a + ·) '' CylRot h x u = CylRot h (a + x) u := by
  ext y
  simp only [Set.mem_image, CylRot, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [add_sub_add_left_eq_sub] using hz
  · intro hy
    refine ⟨y - a, ?_, by abel⟩
    simpa [sub_sub, add_comm a x] using hy

lemma CylRot_image_neg (h : ℝ) (x u : E) :
    Neg.neg '' CylRot h x u = CylRot h (-x) u := by
  ext y
  simp only [Set.mem_image, CylRot, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hsub : -z - -x = -(z - x) := by abel
    rw [hsub, norm_neg, inner_neg_left, neg_sq, abs_neg]
    exact ⟨hz1, hz2⟩
  · intro ⟨hy1, hy2⟩
    refine ⟨-y, ⟨?_, ?_⟩, neg_neg y⟩
    · have hsub : -y - x = -(y - -x) := by abel
      rw [hsub, norm_neg, inner_neg_left, neg_sq]
      exact hy1
    · have hsub : -y - x = -(y - -x) := by abel
      rw [hsub, inner_neg_left, abs_neg]
      exact hy2

lemma CylRot_eq_image (h : ℝ) (x : E) (R : E ≃ₗᵢ[ℝ] E) :
    CylRot h x (R e3) = (x + ·) '' (R '' CylAxis h) := by
  rw [CylAxis_eq_CylRot, CylRot_image_isometry, map_zero, CylRot_image_add, add_zero]

/-- **Volume of a rotated and translated finite circular cylinder.** -/
theorem volume_CylRot (h : ℝ) (x : E) {u : E} (hu : ‖u‖ = 1) :
    volume (CylRot h x u) = ENNReal.ofReal (π * h / 4) := by
  obtain ⟨R, rfl⟩ := exists_isometry_e3 hu
  rw [CylRot_eq_image, Set.image_add_left, measure_preimage_add, R.image_eq_preimage_symm,
    R.symm.measurePreserving.measure_preimage (isClosed_CylAxis h).measurableSet.nullMeasurableSet,
    volume_CylAxis]

lemma mem_CylRot_coord {h : ℝ} (hh : 0 ≤ h) {x u y : E} (hy : y ∈ CylRot h x u) (i : Fin 3) :
    |y i - x i| ≤ (h + 1) / 2 := by
  have h1 : ‖y - x‖ ^ 2 ≤ (1 / 4) + (h / 2) ^ 2 := by
    have ha : ⟪y - x, u⟫ ^ 2 ≤ (h / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy.2 2
    linarith [hy.1]
  have h2 : ‖y - x‖ ^ 2 ≤ ((h + 1) / 2) ^ 2 := by nlinarith
  have h3 : ‖y - x‖ ≤ (h + 1) / 2 := by nlinarith [norm_nonneg (y - x)]
  have h4 := PiLp.norm_apply_le (y - x) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h4
  linarith

/-- Cylinders whose centres differ by at least `h + 2` in one coordinate are disjoint. -/
lemma disjoint_interior_CylRot_of_coord {h : ℝ} (hh : 0 ≤ h) {x u v : E} {i : Fin 3}
    (hx : h + 2 ≤ |x i|) :
    Disjoint (interior (CylRot h x u)) (interior (CylRot h 0 v)) := by
  refine Disjoint.mono interior_subset interior_subset ?_
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have h1 := mem_CylRot_coord hh hy1 i
  have h2 := mem_CylRot_coord hh hy2 i
  simp only [PiLp.zero_apply, sub_zero] at h2
  have h3 : |x i| ≤ |y i - x i| + |y i| := by
    have htri := abs_add_le (x i - y i) (y i)
    rw [sub_add_cancel, abs_sub_comm] at htri
    exact htri
  linarith

/-! ## Far-field Gram-matrix chart -/

/-- Constraints valid for every configuration `(x, u, v)` with `‖u‖ = ‖v‖ = 1` and `‖x‖² ≥ R₂`,
written in terms of `us = ‖x‖² - R₂ ≥ 0`, `p₁ = ⟪x, u⟫`, `p₂ = ⟪x, v⟫`, `η = ⟪u, v⟫`. -/
def FarFieldChart (R2 us p1 p2 η : ℝ) : Prop :=
  0 ≤ us ∧ 0 ≤ 1 - η ^ 2 ∧ 0 ≤ (us + R2) - p1 ^ 2 ∧ 0 ≤ (us + R2) - p2 ^ 2 ∧
    0 ≤ (us + R2) * (1 - η ^ 2) - (p1 ^ 2 + p2 ^ 2 - 2 * η * p1 * p2)

lemma farFieldChart_of_norm_sq {R2 : ℝ} (x : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hs : R2 ≤ ‖x‖ ^ 2) :
    FarFieldChart R2 (‖x‖ ^ 2 - R2) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ := by
  have hcs_uv : |⟪u, v⟫| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm u v
  have h1 : 0 ≤ 1 - ⟪u, v⟫ ^ 2 := by
    nlinarith [abs_le.mp hcs_uv]
  have hcs_xu : |⟪x, u⟫| ≤ ‖x‖ := by
    simpa [hu] using abs_real_inner_le_norm x u
  have hcs_xv : |⟪x, v⟫| ≤ ‖x‖ := by
    simpa [hv] using abs_real_inner_le_norm x v
  have h2 : 0 ≤ ‖x‖ ^ 2 - ⟪x, u⟫ ^ 2 := by
    have : ⟪x, u⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs_xu 2
    linarith
  have h3 : 0 ≤ ‖x‖ ^ 2 - ⟪x, v⟫ ^ 2 := by
    have : ⟪x, v⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs_xv 2
    linarith
  have h4 : 0 ≤ ‖x‖ ^ 2 * (1 - ⟪u, v⟫ ^ 2) -
      (⟪x, u⟫ ^ 2 + ⟪x, v⟫ ^ 2 - 2 * ⟪u, v⟫ * ⟪x, u⟫ * ⟪x, v⟫) := by
    set w : E := (1 - ⟪u, v⟫ ^ 2) • x - (⟪x, u⟫ - ⟪u, v⟫ * ⟪x, v⟫) • u -
      (⟪x, v⟫ - ⟪u, v⟫ * ⟪x, u⟫) • v
    have hwn : 0 ≤ ⟪w, w⟫ := real_inner_self_nonneg
    have hcalc : ⟪w, w⟫ = (1 - ⟪u, v⟫ ^ 2) *
        (‖x‖ ^ 2 * (1 - ⟪u, v⟫ ^ 2) -
          (⟪x, u⟫ ^ 2 + ⟪x, v⟫ ^ 2 - 2 * ⟪u, v⟫ * ⟪x, u⟫ * ⟪x, v⟫)) := by
      have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
      have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
      have huv : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
      have hux : ⟪u, x⟫ = ⟪x, u⟫ := real_inner_comm x u
      have hvx : ⟪v, x⟫ = ⟪x, v⟫ := real_inner_comm x v
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, huu, hvv, hxx, huv, hux, hvx]
      ring
    by_cases hzero : 1 - ⟪u, v⟫ ^ 2 = 0
    · have hpm : ⟪u, v⟫ = 1 ∨ ⟪u, v⟫ = -1 := sq_eq_one_iff.mp (by linarith)
      rcases hpm with hpos | hneg
      · have huv_eq : u = v := by
          have : ‖u - v‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, hu, hv, hpos]; ring
          have : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
          exact sub_eq_zero.mp (norm_eq_zero.mp this)
        rw [hpos, huv_eq]; ring_nf; linarith
      · have huv_eq : u = -v := by
          have : ‖u + v‖ ^ 2 = 0 := by
            rw [norm_add_sq_real, hu, hv, hneg]; ring
          have : ‖u + v‖ = 0 := by nlinarith [norm_nonneg (u + v)]
          exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp this)
        rw [hneg, huv_eq, inner_neg_right]; ring_nf; linarith
    · have hpos : 0 < 1 - ⟪u, v⟫ ^ 2 := lt_of_le_of_ne h1 (Ne.symm hzero)
      rw [hcalc] at hwn
      exact nonneg_of_mul_nonneg_right hwn hpos
  refine ⟨by linarith, h1, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have : ‖x‖ ^ 2 - R2 + R2 = ‖x‖ ^ 2 := by ring
    rw [this]; exact h4

/-! ## Singularity-free orthonormal bisector-frame reduction -/

/-- Explicit 3D cross product on `E = EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3 (a b : E) : E :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma inner_cross3_left (a b : E) : ⟪cross3 a b, a⟫ = 0 := by
  rw [inner_coords]; simp [cross3]; ring

lemma inner_cross3_right (a b : E) : ⟪cross3 a b, b⟫ = 0 := by
  rw [inner_coords]; simp [cross3]; ring

lemma norm_sq_cross3 (a b : E) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [norm_sq_coords, norm_sq_coords, norm_sq_coords, inner_coords]
  simp [cross3]; ring

/-- Given an orthonormal triple `(e₁, e₂, e₃)` in `E`, construct the linear isometry mapping
`y ↦ !₂[⟪y, e₁⟫, ⟪y, e₂⟫, ⟪y, e₃⟫]`. -/
noncomputable def frameIso (e₁ e₂ e₃ : E)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) :
    E ≃ₗᵢ[ℝ] E := by
  let f : E →ₗ[ℝ] E :=
    { toFun := fun y => !₂[⟪y, e₁⟫, ⟪y, e₂⟫, ⟪y, e₃⟫]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [inner_add_left]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [inner_smul_left] }
  let g : E →ₗ[ℝ] E :=
    { toFun := fun y => y 0 • e₁ + y 1 • e₂ + y 2 • e₃
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun r x => by simp [mul_smul, smul_add] }
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact h23
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have h33 : ⟪e₃, e₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h3, one_pow]
  have hfg : ∀ y : E, f (g y) = y := by
    intro y
    ext i
    fin_cases i <;> simp [f, g, inner_add_left, inner_smul_left, h1, h2, h3,
      h12, h13, h23, h21, h31, h32]
  have hg_norm : ∀ y : E, ‖g y‖ = ‖y‖ := by
    intro y
    have hsq : ‖g y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, norm_sq_coords]
      change ⟪y 0 • e₁ + y 1 • e₂ + y 2 • e₃, y 0 • e₁ + y 1 • e₂ + y 2 • e₃⟫ = _
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, h11, h22, h33, h12, h13, h23, h21, h31, h32]
      ring
    nlinarith [norm_nonneg (g y), norm_nonneg y]
  have hg_inj : Function.Injective g := by
    intro x y hxy
    have h0 : ‖g (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hg_norm] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hgf : ∀ x : E, g (f x) = x := by
    have hg_surj : Function.Surjective g :=
      LinearMap.injective_iff_surjective.mp hg_inj
    intro x
    obtain ⟨y, rfl⟩ := hg_surj x
    rw [hfg]
  exact
    { toFun := f
      map_add' := f.map_add'
      map_smul' := f.map_smul'
      invFun := g
      left_inv := hgf
      right_inv := hfg
      norm_map' := fun x => by
        have := hg_norm (f x)
        rw [hgf] at this
        exact this.symm }

/-- Coordinate-sign reflection `S₁ (a, b, c) = (-a, b, c)` as a linear isometry. -/
noncomputable def reflX1 : E ≃ₗᵢ[ℝ] E where
  toFun y := !₂[-y 0, y 1, y 2]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  invFun y := !₂[-y 0, y 1, y 2]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  norm_map' y := by
    change ‖(!₂[-y 0, y 1, y 2] : E)‖ = ‖y‖
    have hsq : ‖(!₂[-y 0, y 1, y 2] : E)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_coords, norm_sq_coords]; simp
    nlinarith [norm_nonneg (!₂[-y 0, y 1, y 2] : E), norm_nonneg y]

/-- Coordinate-sign reflection `S₂ (a, b, c) = (a, -b, c)` as a linear isometry. -/
noncomputable def reflX2 : E ≃ₗᵢ[ℝ] E where
  toFun y := !₂[y 0, -y 1, y 2]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp
  invFun y := !₂[y 0, -y 1, y 2]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  norm_map' y := by
    change ‖(!₂[y 0, -y 1, y 2] : E)‖ = ‖y‖
    have hsq : ‖(!₂[y 0, -y 1, y 2] : E)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_coords, norm_sq_coords]; simp
    nlinarith [norm_nonneg (!₂[y 0, -y 1, y 2] : E), norm_nonneg y]

/-- Interior disjointness is preserved by any homeomorphism (in particular isometries & translations). -/
lemma disjoint_interior_image_homeomorph {A B : Set E} (φ : E ≃ₜ E)
    (hd : Disjoint (interior A) (interior B)) :
    Disjoint (interior (φ '' A)) (interior (φ '' B)) := by
  rw [← φ.image_interior, ← φ.image_interior]
  exact Set.disjoint_image_of_injective φ.injective hd

lemma disjoint_interior_CylRot_isometry {h : ℝ} {x u v : E} (R : E ≃ₗᵢ[ℝ] E)
    (hd : Disjoint (interior (CylRot h x u)) (interior (CylRot h 0 v))) :
    Disjoint (interior (CylRot h (R x) (R u))) (interior (CylRot h 0 (R v))) := by
  have h1 := disjoint_interior_image_homeomorph R.toHomeomorph hd
  simpa [CylRot_image_isometry, map_zero] using h1

lemma disjoint_interior_CylRot_neg_x {h : ℝ} {x u v : E}
    (hd : Disjoint (interior (CylRot h x u)) (interior (CylRot h 0 v))) :
    Disjoint (interior (CylRot h (-x) u)) (interior (CylRot h 0 v)) := by
  have h1 := disjoint_interior_image_homeomorph (Homeomorph.neg E) hd
  change Disjoint (interior (Neg.neg '' CylRot h x u)) (interior (Neg.neg '' CylRot h 0 v)) at h1
  rwa [CylRot_image_neg, CylRot_image_neg, neg_zero] at h1

lemma disjoint_interior_CylRot_swap_axis {h : ℝ} {x u v : E}
    (hd : Disjoint (interior (CylRot h x u)) (interior (CylRot h 0 v))) :
    Disjoint (interior (CylRot h x v)) (interior (CylRot h 0 u)) := by
  have h1 := disjoint_interior_image_homeomorph (Homeomorph.addLeft (-x)) hd
  have h2 := disjoint_interior_image_homeomorph (Homeomorph.neg E) h1
  change Disjoint (interior (Neg.neg '' ((-x + ·) '' CylRot h x u)))
    (interior (Neg.neg '' ((-x + ·) '' CylRot h 0 v))) at h2
  rw [CylRot_image_add, CylRot_image_add, neg_add_cancel, add_zero,
    CylRot_image_neg, CylRot_image_neg, neg_zero, neg_neg] at h2
  exact h2.symm

/-- Existence of a unit vector orthogonal to a given unit vector in `ℝ³`. -/
lemma exists_unit_perp {e : E} (he : ‖e‖ = 1) : ∃ w : E, ‖w‖ = 1 ∧ ⟪w, e⟫ = 0 := by
  obtain ⟨R, hR⟩ := exists_isometry_e3 he
  let e1 : E := EuclideanSpace.single 0 1
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have h13 : ⟪e1, e3⟫ = 0 := by rw [inner_coords]; simp [e1, e3]
  refine ⟨R e1, ?_, ?_⟩
  · rw [R.norm_map, he1]
  · rw [← hR, R.inner_map_map, h13]

/-- Algebraic Weierstrass half-angle parameterization on `η ∈ [0, 1]`. -/
lemma weierstrass_half_angle {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 107 / 256 ∧
      (1 - t ^ 2) / (1 + t ^ 2) = Real.sqrt ((1 + η) / 2) ∧
      (2 * t) / (1 + t ^ 2) = Real.sqrt ((1 - η) / 2) := by
  set c : ℝ := Real.sqrt ((1 + η) / 2)
  set st : ℝ := Real.sqrt ((1 - η) / 2)
  have hc_sq : c ^ 2 = (1 + η) / 2 := Real.sq_sqrt (by linarith)
  have hst_sq : st ^ 2 = (1 - η) / 2 := Real.sq_sqrt (by linarith)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hst_nn : 0 ≤ st := Real.sqrt_nonneg _
  set t : ℝ := st / (1 + c)
  have ht_nn : 0 ≤ t := div_nonneg hst_nn (by linarith)
  have hden_eq : 1 + t ^ 2 = 2 / (1 + c) := by
    have : 1 + c ≠ 0 := by linarith
    rw [show t = st / (1 + c) from rfl]; field_simp; nlinarith [hc_sq, hst_sq]
  have hct_eq : (1 - t ^ 2) / (1 + t ^ 2) = c := by
    have : 1 + c ≠ 0 := by linarith
    rw [hden_eq, show t = st / (1 + c) from rfl]; field_simp; nlinarith [hc_sq, hst_sq]
  have hst_eq : (2 * t) / (1 + t ^ 2) = st := by
    have : 1 + c ≠ 0 := by linarith
    rw [hden_eq, show t = st / (1 + c) from rfl]; field_simp
  have ht_le1 : t ≤ 1 := by
    rw [show t = st / (1 + c) from rfl, div_le_one (by linarith)]
    nlinarith [hc_sq, hst_sq]
  have hdp2 : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have hc2 : 1 / 2 ≤ (1 - t ^ 2) ^ 2 / (1 + t ^ 2) ^ 2 := by
    rw [← div_pow, hct_eq, hc_sq]; linarith
  have h4 : (1 + t ^ 2) ^ 2 ≤ 2 * (1 - t ^ 2) ^ 2 := by
    have := (le_div_iff₀ hdp2).mp hc2
    linarith
  have hfac : (t ^ 2 + 2 * t - 1) * (t ^ 2 - 2 * t - 1) = t ^ 4 - 6 * t ^ 2 + 1 := by ring
  have hneg : t ^ 2 - 2 * t - 1 < 0 := by nlinarith
  have ht_quad : t ^ 2 + 2 * t - 1 ≤ 0 := by nlinarith
  have ht_ub : t ≤ 107 / 256 := by
    by_contra hgt
    push Not at hgt
    nlinarith
  exact ⟨t, ht_nn, ht_ub, hct_eq, hst_eq⟩

/-- Existence of a linear isometry mapping two unit vectors with `0 ≤ ⟪u, v⟫` into the
bisector frame `!₂[st, 0, c]` and `!₂[-st, 0, c]`. -/
lemma exists_bisector_iso {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hη0 : 0 ≤ ⟪u, v⟫) :
    let c := Real.sqrt ((1 + ⟪u, v⟫) / 2)
    let st := Real.sqrt ((1 - ⟪u, v⟫) / 2)
    ∃ R : E ≃ₗᵢ[ℝ] E, R u = !₂[st, 0, c] ∧ R v = !₂[-st, 0, c] := by
  set η : ℝ := ⟪u, v⟫
  have hη1 : η ≤ 1 := by
    have := abs_real_inner_le_norm u v
    rw [hu, hv, mul_one] at this
    exact (abs_le.mp this).2
  set c : ℝ := Real.sqrt ((1 + η) / 2)
  set st : ℝ := Real.sqrt ((1 - η) / 2)
  have hc_sq : c ^ 2 = (1 + η) / 2 := Real.sq_sqrt (by linarith)
  have hst_sq : st ^ 2 = (1 - η) / 2 := Real.sq_sqrt (by linarith)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hst_nn : 0 ≤ st := Real.sqrt_nonneg _
  set e₃ : E := (1 / (2 * c)) • (u + v)
  have he3_norm : ‖e₃‖ = 1 := by
    have hsq : ‖u + v‖ ^ 2 = (2 * c) ^ 2 := by
      rw [norm_add_sq_real, hu, hv]; nlinarith [hc_sq]
    have hn : ‖u + v‖ = 2 * c := by nlinarith [norm_nonneg (u + v)]
    rw [show e₃ = (1 / (2 * c)) • (u + v) from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity), hn]; field_simp
  have hu_e3 : ⟪u, e₃⟫ = c := by
    rw [show e₃ = (1 / (2 * c)) • (u + v) from rfl, inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, hu]
    field_simp; nlinarith [hc_sq]
  have hv_e3 : ⟪v, e₃⟫ = c := by
    rw [show e₃ = (1 / (2 * c)) • (u + v) from rfl, inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, hv, real_inner_comm u v]
    field_simp; nlinarith [hc_sq]
  have he1_ex : ∃ e₁ : E, ‖e₁‖ = 1 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪u, e₁⟫ = st ∧ ⟪v, e₁⟫ = -st := by
    by_cases hst0 : st = 0
    · obtain ⟨w, hw1, hwp⟩ := exists_unit_perp he3_norm
      have hη_eq1 : η = 1 := by nlinarith [hst_sq]
      have huv_eq : u = v := by
        have : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv]; linarith [hη_eq1]
        have : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
        exact sub_eq_zero.mp (norm_eq_zero.mp this)
      have hc_eq1 : c = 1 := by nlinarith [hc_sq]
      have hu_eq_e3 : u = e₃ := by
        rw [show e₃ = (1 / (2 * c)) • (u + v) from rfl, huv_eq, hc_eq1]; module
      refine ⟨w, hw1, hwp, ?_, ?_⟩
      · rw [hu_eq_e3, real_inner_comm, hwp, hst0]
      · rw [← huv_eq, hu_eq_e3, real_inner_comm, hwp, hst0, neg_zero]
    · have hst_pos : 0 < st := lt_of_le_of_ne hst_nn (Ne.symm hst0)
      let e₁ : E := (1 / (2 * st)) • (u - v)
      have h1n : ‖e₁‖ = 1 := by
        have hsq : ‖u - v‖ ^ 2 = (2 * st) ^ 2 := by
          rw [norm_sub_sq_real, hu, hv]; nlinarith [hst_sq]
        have hn : ‖u - v‖ = 2 * st := by nlinarith [norm_nonneg (u - v)]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hn]; field_simp
      have h13 : ⟪e₁, e₃⟫ = 0 := by
        simp only [e₁, e₃, inner_smul_left, inner_smul_right, inner_sub_left,
          inner_add_right, conj_trivial, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
        ring
      have hu1 : ⟪u, e₁⟫ = st := by
        simp only [e₁, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hu]
        field_simp; nlinarith [hst_sq]
      have hv1 : ⟪v, e₁⟫ = -st := by
        simp only [e₁, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hv]
        rw [real_inner_comm u v]
        field_simp; nlinarith [hst_sq]
      exact ⟨e₁, h1n, h13, hu1, hv1⟩
  obtain ⟨e₁, he1_norm, h13, hu_e1, hv_e1⟩ := he1_ex
  set e₂ : E := cross3 e₃ e₁
  have h12 : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3_right e₃ e₁
  have h23 : ⟪e₂, e₃⟫ = 0 := inner_cross3_left e₃ e₁
  have he2_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [norm_sq_cross3, he3_norm, he1_norm, real_inner_comm e₁ e₃, h13]; ring
    nlinarith [norm_nonneg e₂]
  let R := frameIso e₁ e₂ e₃ he1_norm he2_norm he3_norm h12 h13 h23
  have hu_e2 : ⟪u, e₂⟫ = 0 := by
    have : ‖R u‖ ^ 2 = 1 := by rw [R.norm_map, hu, one_pow]
    rw [norm_sq_coords] at this
    change ⟪u, e₁⟫ ^ 2 + ⟪u, e₂⟫ ^ 2 + ⟪u, e₃⟫ ^ 2 = 1 at this
    rw [hu_e1, hu_e3] at this
    nlinarith [hc_sq, hst_sq]
  have hv_e2 : ⟪v, e₂⟫ = 0 := by
    have : ‖R v‖ ^ 2 = 1 := by rw [R.norm_map, hv, one_pow]
    rw [norm_sq_coords] at this
    change ⟪v, e₁⟫ ^ 2 + ⟪v, e₂⟫ ^ 2 + ⟪v, e₃⟫ ^ 2 = 1 at this
    rw [hv_e1, hv_e3] at this
    nlinarith [hc_sq, hst_sq]
  refine ⟨R, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [R, frameIso, hu_e1, hu_e2, hu_e3]
  · ext i; fin_cases i <;> simp [R, frameIso, hv_e1, hv_e2, hv_e3]

/-- **Bisector-frame reduction theorem.**
Given any configuration `(x, u, v)` with `‖u‖ = ‖v‖ = 1`, `‖x‖² ≤ 1 + h²`, and
`Disjoint (interior (CylRot h x u)) (interior (CylRot h 0 v))`, if `Qeval` is invariant under
the `D₄` sign/swap symmetries of `(p₁, p₂, η)` and satisfies `BisectorShellNonpos h Qeval`, then
`Qeval ‖x‖² ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ ≤ 0`. -/
theorem bisector_shell_reduction {h : ℝ} {Qeval : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h_sw : ∀ s p₁ p₂ η, Qeval s p₂ p₁ η = Qeval s p₁ p₂ η)
    (h_fx : ∀ s p₁ p₂ η, Qeval s (-p₁) (-p₂) η = Qeval s p₁ p₂ η)
    (h_fu : ∀ s p₁ p₂ η, Qeval s (-p₁) p₂ (-η) = Qeval s p₁ p₂ η)
    (hshell : BisectorShellNonpos h Qeval)
    {x u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hs : ‖x‖ ^ 2 ≤ 1 + h ^ 2)
    (hd : Disjoint (interior (CylRot h x u)) (interior (CylRot h 0 v))) :
    Qeval (‖x‖ ^ 2) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ ≤ 0 := by
  suffices hpos_eta : ∀ u₀ : E, ‖u₀‖ = 1 → 0 ≤ ⟪u₀, v⟫ →
      Disjoint (interior (CylRot h x u₀)) (interior (CylRot h 0 v)) →
      Qeval (‖x‖ ^ 2) ⟪x, u₀⟫ ⟪x, v⟫ ⟪u₀, v⟫ ≤ 0 by
    by_cases hη : 0 ≤ ⟪u, v⟫
    · exact hpos_eta u hu hη hd
    · have h1 := hpos_eta (-u) (by rw [norm_neg, hu]) (by rw [inner_neg_left]; linarith)
        (by rw [CylRot_neg_axis]; exact hd)
      simpa only [inner_neg_right, inner_neg_left, h_fu] using h1
  intro u₀ hu₀ hη0 hd₀
  have hη1 : ⟪u₀, v⟫ ≤ 1 := by
    have := abs_real_inner_le_norm u₀ v
    rw [hu₀, hv, mul_one] at this
    exact (abs_le.mp this).2
  obtain ⟨t, ht_nn, ht_ub, hct_eq, hst_eq⟩ := weierstrass_half_angle hη0 hη1
  obtain ⟨R, hRu, hRv⟩ := exists_bisector_iso hu₀ hv hη0
  set c : ℝ := Real.sqrt ((1 + ⟪u₀, v⟫) / 2)
  set st : ℝ := Real.sqrt ((1 - ⟪u₀, v⟫) / 2)
  set u' : E := !₂[st, 0, c]
  set v' : E := !₂[-st, 0, c]
  set y : E := R x
  have hd_y : Disjoint (interior (CylRot h y u')) (interior (CylRot h 0 v')) := by
    rw [show y = R x from rfl, ← hRu, ← hRv]
    exact disjoint_interior_CylRot_isometry R hd₀
  have hyn : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by rw [show y = R x from rfl, R.norm_map]
  have hyp1 : ⟪y, u'⟫ = ⟪x, u₀⟫ := by rw [show y = R x from rfl, ← hRu, R.inner_map_map]
  have hyp2 : ⟪y, v'⟫ = ⟪x, v⟫ := by rw [show y = R x from rfl, ← hRv, R.inner_map_map]
  have hyeta : ⟪u', v'⟫ = ⟪u₀, v⟫ := by rw [← hRu, ← hRv, R.inner_map_map]
  have hstep_y3 : ∃ z₁ : E, 0 ≤ z₁ 2 ∧ ‖z₁‖ ^ 2 = ‖y‖ ^ 2 ∧
      Disjoint (interior (CylRot h z₁ u')) (interior (CylRot h 0 v')) ∧
      Qeval (‖z₁‖ ^ 2) ⟪z₁, u'⟫ ⟪z₁, v'⟫ ⟪u', v'⟫ =
        Qeval (‖y‖ ^ 2) ⟪y, u'⟫ ⟪y, v'⟫ ⟪u', v'⟫ := by
    by_cases h3 : 0 ≤ y 2
    · exact ⟨y, h3, rfl, hd_y, rfl⟩
    · refine ⟨-y, ?_, by rw [norm_neg], disjoint_interior_CylRot_neg_x hd_y, ?_⟩
      · change 0 ≤ -y 2; linarith
      · rw [norm_neg, inner_neg_left, inner_neg_left, h_fx]
  obtain ⟨z₁, hz1_2, hz1_n, hdz1, hz1_Q⟩ := hstep_y3
  have hstep_y1 : ∃ z₂ : E, 0 ≤ z₂ 0 ∧ 0 ≤ z₂ 2 ∧ ‖z₂‖ ^ 2 = ‖z₁‖ ^ 2 ∧
      Disjoint (interior (CylRot h z₂ u')) (interior (CylRot h 0 v')) ∧
      Qeval (‖z₂‖ ^ 2) ⟪z₂, u'⟫ ⟪z₂, v'⟫ ⟪u', v'⟫ =
        Qeval (‖z₁‖ ^ 2) ⟪z₁, u'⟫ ⟪z₁, v'⟫ ⟪u', v'⟫ := by
    by_cases h1 : 0 ≤ z₁ 0
    · exact ⟨z₁, h1, hz1_2, rfl, hdz1, rfl⟩
    · have hru : reflX1 u' = v' := by ext i; fin_cases i <;> simp [reflX1, u', v']
      have hrv : reflX1 v' = u' := by ext i; fin_cases i <;> simp [reflX1, u', v']
      have hd1 := disjoint_interior_CylRot_isometry reflX1 hdz1
      rw [hru, hrv] at hd1
      have hd2 := disjoint_interior_CylRot_swap_axis hd1
      refine ⟨reflX1 z₁, ?_, hz1_2, by rw [reflX1.norm_map], hd2, ?_⟩
      · change 0 ≤ -z₁ 0; linarith
      · have hp1 : ⟪reflX1 z₁, u'⟫ = ⟪z₁, v'⟫ := by
          rw [← hrv, reflX1.inner_map_map]
        have hp2 : ⟪reflX1 z₁, v'⟫ = ⟪z₁, u'⟫ := by
          rw [← hru, reflX1.inner_map_map]
        rw [reflX1.norm_map, hp1, hp2, h_sw]
  obtain ⟨z₂, hz2_0, hz2_2, hz2_n, hdz2, hz2_Q⟩ := hstep_y1
  have hstep_y2 : ∃ z₃ : E, 0 ≤ z₃ 1 ∧ z₃ 0 = z₂ 0 ∧ z₃ 2 = z₂ 2 ∧ ‖z₃‖ ^ 2 = ‖z₂‖ ^ 2 ∧
      Disjoint (interior (CylRot h z₃ u')) (interior (CylRot h 0 v')) := by
    by_cases h2 : 0 ≤ z₂ 1
    · exact ⟨z₂, h2, rfl, rfl, rfl, hdz2⟩
    · refine ⟨reflX2 z₂, ?_, rfl, rfl, by rw [reflX2.norm_map], ?_⟩
      · change 0 ≤ -z₂ 1; linarith
      · have hru : reflX2 u' = u' := by ext i; fin_cases i <;> simp [reflX2, u']
        have hrv : reflX2 v' = v' := by ext i; fin_cases i <;> simp [reflX2, v']
        have := disjoint_interior_CylRot_isometry reflX2 hdz2
        rwa [hru, hrv] at this
  obtain ⟨z₃, hz3_1, hz3_0, hz3_2, hz3_n, hdz3⟩ := hstep_y2
  have hz3_eq : !₂[z₃ 0, z₃ 1, z₃ 2] = z₃ := by ext i; fin_cases i <;> rfl
  have hQ_chain : Qeval (‖x‖ ^ 2) ⟪x, u₀⟫ ⟪x, v⟫ ⟪u₀, v⟫ =
      Qeval (z₃ 0 ^ 2 + z₃ 1 ^ 2 + z₃ 2 ^ 2)
        (z₃ 0 * st + z₃ 2 * c) (-z₃ 0 * st + z₃ 2 * c) (c ^ 2 - st ^ 2) := by
    rw [← hyn, ← hyp1, ← hyp2, ← hyeta, ← hz1_Q, ← hz2_Q, ← hz3_n, norm_sq_coords]
    have hp1 : ⟪z₂, u'⟫ = z₃ 0 * st + z₃ 2 * c := by
      rw [inner_coords]; simp [u', hz3_0, hz3_2]
    have hp2 : ⟪z₂, v'⟫ = -z₃ 0 * st + z₃ 2 * c := by
      rw [inner_coords]; simp [v', hz3_0, hz3_2]
    have heta' : ⟪u', v'⟫ = c ^ 2 - st ^ 2 := by
      rw [inner_coords]; simp [u', v']; ring
    rw [hp1, hp2, heta']
  rw [hQ_chain]
  have hfinal := hshell (z₃ 0) (z₃ 1) (z₃ 2) t
    (hz3_0.symm ▸ hz2_0) hz3_1 (hz3_2.symm ▸ hz2_2) ht_nn ht_ub
  simp only [hct_eq, hst_eq] at hfinal
  refine hfinal ?_ ?_
  · rw [← norm_sq_coords, hz3_n, hz2_n, hz1_n, hyn]; exact hs
  · rwa [hz3_eq]

end CongruentCylinders
