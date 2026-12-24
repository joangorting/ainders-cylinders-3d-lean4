/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CongruentCylinders.Geometry
public import CongruentCylinders.CongruentCohnElkies
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# From kernels to density bounds for freely rotating finite 3D circular cylinders

`deltaCong_le_of_kernel` turns a kernel with nonnegative-definite Fourier transform, normalised at
frequency zero and nonpositive on all interior-disjoint cylinder configurations, into an upper
bound for `deltaCong h`.
-/

@[expose] public section

namespace CongruentCylinders

open Real MeasureTheory Filter
open scoped ENNReal BigOperators

/-! ## Grid of cubes -/

/-- Half-open cube of side `2 s` with corner `2 s k`. -/
def gridBox (s : ℝ) (k : ℤ × ℤ × ℤ) : Set E :=
  {y : E | ∀ i, 2 * s * intVec k i ≤ y i ∧ y i < 2 * s * (intVec k i + 1)}

lemma gridBox_eq_preimage (s : ℝ) (k : ℤ × ℤ × ℤ) : gridBox s k =
    (WithLp.ofLp : E → (Fin 3 → ℝ)) ⁻¹'
      Set.univ.pi fun i => Set.Ico (2 * s * intVec k i) (2 * s * (intVec k i + 1)) := by
  ext y; simp [gridBox]

lemma measurableSet_gridBox (s : ℝ) (k : ℤ × ℤ × ℤ) : MeasurableSet (gridBox s k) := by
  rw [gridBox_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.continuous_ofLp 2 _).measurable

lemma volume_gridBox {s : ℝ} (hs : 0 < s) (k : ℤ × ℤ × ℤ) :
    volume (gridBox s k) = ENNReal.ofReal ((2 * s) ^ 3) := by
  rw [gridBox_eq_preimage, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico]
  have hlen : ∀ i, 2 * s * (intVec k i + 1) - 2 * s * intVec k i = 2 * s := fun i => by ring
  simp_rw [hlen]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]

lemma pairwiseDisjoint_gridBox {s : ℝ} (hs : 0 < s) :
    Set.PairwiseDisjoint (Set.univ : Set (ℤ × ℤ × ℤ)) (gridBox s) := by
  intro k₁ _ k₂ _ hne
  change Disjoint (gridBox s k₁) (gridBox s k₂)
  rw [Set.disjoint_left]
  intro y h1 h2
  apply hne
  have key : ∀ (z : ℝ) (m n : ℤ), (2 * s * m ≤ z ∧ z < 2 * s * (m + 1)) →
      (2 * s * n ≤ z ∧ z < 2 * s * (n + 1)) → m = n := by
    intro z m n ⟨a1, a2⟩ ⟨b1, b2⟩
    have h2s : 0 < 2 * s := by linarith
    have c1 : (m : ℝ) < n + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt a1 b2) h2s.le
    have c2 : (n : ℝ) < m + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt b1 a2) h2s.le
    have c1' : m < n + 1 := by exact_mod_cast c1
    have c2' : n < m + 1 := by exact_mod_cast c2
    omega
  exact Prod.ext (key _ _ _ (h1 0) (h2 0))
    (Prod.ext (key _ _ _ (h1 1) (h2 1)) (key _ _ _ (h1 2) (h2 2)))

/-! ## Kernels -/

/-- The analytic hypotheses on a kernel `Q` with Fourier data `Qhat`, for Gaussian parameter
`ra ^ 2` and cylinder height `h`. -/
structure KernelWitness (h ra : ℝ) (Q Qhat : (Fin 3 → ℝ) → E → E → ℝ) : Prop where
  /-- `Qhat` is the Fourier transform of `Q` (Poisson summation form). -/
  fourier : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → PoissonPair
    (fun x => Q x u v * Real.exp (-(ra ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)))
    (fun ξ => (Real.sqrt π / ra) ^ 3 * (Qhat (fun i => π / ra * ξ i) u v *
      Real.exp (-1 * ((π / ra * ξ 0) ^ 2 + (π / ra * ξ 1) ^ 2 + (π / ra * ξ 2) ^ 2))))
  /-- Real-symmetric positive semidefiniteness of the Fourier transform. -/
  psd : ∀ (w : Fin 3 → ℝ) (A : Finset (E × E)) (r : E × E → ℝ), (∀ p ∈ A, ‖p.2‖ = 1) →
    0 ≤ ∑ p ∈ A, ∑ q ∈ A, r p * r q * Qhat w p.2 q.2
  /-- Dominance at frequency zero. -/
  dc : ∀ A : Finset (E × E), (∀ p ∈ A, ‖p.2‖ = 1) →
    0 ≤ ∑ p ∈ A, ∑ q ∈ A, (Qhat 0 p.2 q.2 - 1)
  /-- Nonpositivity on all interior-disjoint cylinder configurations. -/
  ext : ∀ x u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
    Disjoint (interior (CylRot h x u)) (interior (CylRot h 0 v)) → Q (fun i => x i) u v ≤ 0
  /-- Rotation invariance at the origin. -/
  diag : ∀ u : E, ‖u‖ = 1 → Q 0 u u = Q 0 e3 e3

section Bound

variable {h ra : ℝ} {Q Qhat : (Fin 3 → ℝ) → E → E → ℝ}

/-- Counting bound: number of cylinders with centre in a slightly enlarged cube of side `2 S`. -/
lemma packing_box_card (hh : 0 ≤ h) (hra : 0 < ra) (hK : KernelWitness h ra Q Qhat)
    {X : Set (E × E)} (hX : CongruentPacking h X) (c : Fin 3 → ℝ) {S : ℝ} (hS : 0 < S)
    (A : Finset (E × E)) (hAX : (A : Set (E × E)) ⊆ X)
    (hbox : ∀ p ∈ A, ∀ i, |p.1 i - c i| ≤ S + (h + 1) / 2) :
    (Real.sqrt π / ra) ^ 3 * (A.card : ℝ) ^ 2 ≤
      (2 * S + 2 * (h + 2)) ^ 3 * ((A.card : ℝ) * Q 0 e3 e3) := by
  have hunit : ∀ p ∈ A, ‖p.2‖ = 1 := fun p hp => hX.1 p (hAX hp)
  have hc : 0 < (Real.sqrt π / ra) ^ 3 := by
    have : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  refine cohn_elkies_congruent (L := 2 * S + 2 * (h + 2))
    (F := fun u v x => Q x u v * Real.exp (-(ra ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)))
    (G := fun u v ξ => (Real.sqrt π / ra) ^ 3 * (Qhat (fun i => π / ra * ξ i) u v *
      Real.exp (-1 * ((π / ra * ξ 0) ^ 2 + (π / ra * ξ 1) ^ 2 + (π / ra * ξ 2) ^ 2))))
    (by positivity) A
    (fun p hp q hq => hK.fourier p.2 q.2 (hunit p hp) (hunit q hq)) ?_ ?_ ?_ ?_
  · intro ξ r
    have h1 := hK.psd (fun i => π / ra * ξ i) A r hunit
    have e := Real.exp_pos
      (-1 * ((π / ra * ξ 0) ^ 2 + (π / ra * ξ 1) ^ 2 + (π / ra * ξ 2) ^ 2))
    refine (mul_nonneg (mul_nonneg hc.le e.le) h1).trans_eq ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  · have h1 := hK.dc A hunit
    have h2 : ∑ p ∈ A, ∑ q ∈ A, (Qhat 0 p.2 q.2 - 1) =
        (∑ p ∈ A, ∑ q ∈ A, Qhat 0 p.2 q.2) - (A.card : ℝ) ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    rw [h2, sub_nonneg] at h1
    refine (mul_le_mul_of_nonneg_left h1 hc.le).trans_eq ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hz : (fun i : Fin 3 => π / ra * (0 : Fin 3 → ℝ) i) = 0 := by ext i; simp
    rw [hz]
    simp
  · intro p hp q hq n hne
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    set x : E := WithLp.toLp 2 fun i => (p.1 i - q.1 i) + (2 * S + 2 * (h + 2)) * intVec n i
      with hx
    refine hK.ext x p.2 q.2 (hunit p hp) (hunit q hq) ?_
    by_cases hn : n = (0, 0, 0)
    · have hpq : p ≠ q := by
        rcases hne with h1 | h1
        · exact h1
        · exact absurd hn h1
      have hxe : x = p.1 - q.1 := by
        ext i; rw [hx, hn]; fin_cases i <;> simp
      rw [hxe]
      have hd := hX.2 (hAX hp) (hAX hq) hpq
      have htr := disjoint_interior_image_homeomorph (Homeomorph.addLeft (-q.1)) hd
      change Disjoint (interior ((-q.1 + ·) '' CylRot h p.1 p.2))
        (interior ((-q.1 + ·) '' CylRot h q.1 q.2)) at htr
      rw [CylRot_image_add, CylRot_image_add, neg_add_cancel] at htr
      simpa [sub_eq_add_neg, add_comm] using htr
    · obtain ⟨i, hi⟩ : ∃ i, (1 : ℝ) ≤ |intVec n i| := by
        by_contra hcon
        push Not at hcon
        apply hn
        have key : ∀ m : ℤ, |(m : ℝ)| < 1 → m = 0 := fun m hm =>
          Int.abs_lt_one_iff.mp (by exact_mod_cast hm)
        exact Prod.ext (key _ (hcon 0)) (Prod.ext (key _ (hcon 1)) (key _ (hcon 2)))
      refine disjoint_interior_CylRot_of_coord hh (i := i) ?_
      have h1 : |p.1 i - q.1 i| ≤ 2 * S + (h + 1) := by
        have := abs_sub (p.1 i - c i) (q.1 i - c i)
        rw [show p.1 i - c i - (q.1 i - c i) = p.1 i - q.1 i by ring] at this
        linarith [hbox p hp i, hbox q hq i]
      have hLp : 0 < 2 * S + 2 * (h + 2) := by positivity
      have h2 : 2 * S + 2 * (h + 2) ≤ |(2 * S + 2 * (h + 2)) * intVec n i| := by
        rw [abs_mul, abs_of_pos hLp]; nlinarith
      have h3 := abs_sub_abs_le_abs_sub ((2 * S + 2 * (h + 2)) * intVec n i)
        (-(p.1 i - q.1 i))
      rw [abs_neg, sub_neg_eq_add, add_comm ((2 * S + 2 * (h + 2)) * intVec n i)] at h3
      change h + 2 ≤ |(p.1 i - q.1 i) + (2 * S + 2 * (h + 2)) * intVec n i|
      linarith
  · intro p hp
    simp [hK.diag p.2 (hunit p hp)]

lemma kernel_origin_pos (hh : 0 ≤ h) (hra : 0 < ra) (hK : KernelWitness h ra Q Qhat) :
    0 < Q 0 e3 e3 := by
  have hX : CongruentPacking h {((0 : E), e3)} :=
    ⟨fun p hp => by rw [Set.mem_singleton_iff.mp hp]; exact norm_e3,
      Set.pairwiseDisjoint_singleton _ _⟩
  have h1 := packing_box_card hh hra hK hX 0 one_pos {((0 : E), e3)} (by simp) (by
    intro p hp i
    rw [Finset.mem_singleton.mp hp]
    simp only [PiLp.zero_apply, Pi.zero_apply, sub_zero, abs_zero]
    positivity)
  have hc : 0 < (Real.sqrt π / ra) ^ 3 := by
    have : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  simp only [Finset.card_singleton, Nat.cast_one, one_pow, mul_one, one_mul] at h1
  exact (mul_pos_iff_of_pos_left (by positivity)).mp (lt_of_lt_of_le hc h1)

/-- Linear form of the counting bound. -/
lemma packing_box_card_le (hh : 0 ≤ h) (hra : 0 < ra) (hK : KernelWitness h ra Q Qhat)
    {X : Set (E × E)} (hX : CongruentPacking h X) (c : Fin 3 → ℝ) {S : ℝ} (hS : 0 < S)
    (A : Finset (E × E)) (hAX : (A : Set (E × E)) ⊆ X)
    (hbox : ∀ p ∈ A, ∀ i, |p.1 i - c i| ≤ S + (h + 1) / 2) :
    (A.card : ℝ) ≤ Q 0 e3 e3 * (ra / Real.sqrt π) ^ 3 * (2 * S + 2 * (h + 2)) ^ 3 := by
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have h0 := kernel_origin_pos hh hra hK
  rcases Nat.eq_zero_or_pos A.card with hc0 | hcpos
  · rw [hc0, Nat.cast_zero]; positivity
  · have hA : (0 : ℝ) < A.card := Nat.cast_pos.mpr hcpos
    have h1 := packing_box_card hh hra hK hX c hS A hAX hbox
    have h2 : (Real.sqrt π / ra) ^ 3 * (A.card : ℝ) ≤
        (2 * S + 2 * (h + 2)) ^ 3 * Q 0 e3 e3 := by
      refine le_of_mul_le_mul_right ?_ hA
      linarith
    have h3 : (ra / Real.sqrt π) ^ 3 * (Real.sqrt π / ra) ^ 3 = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm ra, div_self (by positivity), one_pow]
    calc (A.card : ℝ) = (ra / Real.sqrt π) ^ 3 * ((Real.sqrt π / ra) ^ 3 * A.card) := by
          rw [← mul_assoc, h3, one_mul]
      _ ≤ (ra / Real.sqrt π) ^ 3 * ((2 * S + 2 * (h + 2)) ^ 3 * Q 0 e3 e3) := by gcongr
      _ = _ := by ring

/-- The union of all cylinders of the packing. -/
def cylUnion (h : ℝ) (X : Set (E × E)) : Set E := ⋃ p ∈ X, CylRot h p.1 p.2

lemma cell_volume_bound (hh : 0 ≤ h) (hra : 0 < ra) (hK : KernelWitness h ra Q Qhat)
    {X : Set (E × E)} (hX : CongruentPacking h X) {S : ℝ} (hS : 0 < S) (k : ℤ × ℤ × ℤ) :
    volume (cylUnion h X ∩ gridBox S k) ≤ ENNReal.ofReal
      (Q 0 e3 e3 * (ra / Real.sqrt π) ^ 3 * (2 * S + 2 * (h + 2)) ^ 3 * (π * h / 4)) := by
  let c : Fin 3 → ℝ := fun i => S * (2 * intVec k i + 1)
  let Y : Set (E × E) := {p ∈ X | ∀ i, |p.1 i - c i| ≤ S + (h + 1) / 2}
  set B := Q 0 e3 e3 * (ra / Real.sqrt π) ^ 3 * (2 * S + 2 * (h + 2)) ^ 3
  have hcard : ∀ A : Finset (E × E), (A : Set (E × E)) ⊆ Y → (A.card : ℝ) ≤ B := fun A hA =>
    packing_box_card_le hh hra hK hX c hS A (fun p hp => (hA hp).1) fun p hp => (hA hp).2
  have hfin : Y.Finite := by
    by_contra hinf
    obtain ⟨A, hA, hAc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊max B 0⌋₊ + 1)
    have h1 := hcard A hA
    rw [hAc] at h1
    push_cast at h1
    linarith [Nat.lt_floor_add_one (max B 0), le_max_left B 0]
  have hsub : cylUnion h X ∩ gridBox S k ⊆ ⋃ p ∈ hfin.toFinset, CylRot h p.1 p.2 := by
    rintro y ⟨hy, hyk⟩
    obtain ⟨p, hpX, hyp⟩ := Set.mem_iUnion₂.mp hy
    refine Set.mem_iUnion₂.mpr ⟨p, hfin.mem_toFinset.mpr ⟨hpX, fun i => ?_⟩, hyp⟩
    have h1 := abs_le.mp (mem_CylRot_coord hh hyp i)
    have h2 := hyk i
    simp only [c]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hV : 0 ≤ π * h / 4 := by positivity
  calc volume (cylUnion h X ∩ gridBox S k)
      ≤ volume (⋃ p ∈ hfin.toFinset, CylRot h p.1 p.2) := measure_mono hsub
    _ ≤ ∑ p ∈ hfin.toFinset, volume (CylRot h p.1 p.2) := measure_biUnion_finset_le _ _
    _ = ∑ _p ∈ hfin.toFinset, ENNReal.ofReal (π * h / 4) :=
        Finset.sum_congr rfl fun p hp =>
          volume_CylRot h _ (hX.1 p (hfin.mem_toFinset.mp hp).1)
    _ = ENNReal.ofReal ((hfin.toFinset.card : ℝ) * (π * h / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (hcard _ (by simp)) hV)

/-- Volume of a set in a ball, given a uniform bound on every cube of the grid. -/
lemma volume_ball_inter_le {U : Set E} {S B : ℝ} (hS : 0 < S)
    (hU : ∀ k, volume (U ∩ gridBox S k) ≤ ENNReal.ofReal B) {R : ℝ} (hR : 0 < R) :
    volume (U ∩ Metric.ball (0 : E) R) / volume (Metric.ball (0 : E) R) ≤
      ENNReal.ofReal (B / (2 * S) ^ 3 * (1 + 4 * S / R) ^ 3) := by
  classical
  have h2S : 0 < 2 * S := by positivity
  let N : ℤ := ⌈R / (2 * S)⌉ + 1
  let I : Finset ℤ := Finset.Icc (-N) N
  let act : Finset (ℤ × ℤ × ℤ) :=
    (I ×ˢ (I ×ˢ I)).filter fun k => (gridBox S k ∩ Metric.ball (0 : E) R).Nonempty
  have hcover : Metric.ball (0 : E) R ⊆ ⋃ k ∈ act, gridBox S k := by
    intro y hy
    have hyn : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hfl : ∀ i, 2 * S * (⌊y i / (2 * S)⌋ : ℝ) ≤ y i ∧
        y i < 2 * S * ((⌊y i / (2 * S)⌋ : ℝ) + 1) := fun i => by
      have h1 := (le_div_iff₀ h2S).mp (Int.floor_le (y i / (2 * S)))
      have h2 := (div_lt_iff₀ h2S).mp (Int.lt_floor_add_one (y i / (2 * S)))
      constructor <;> linarith
    have hI : ∀ i, ⌊y i / (2 * S)⌋ ∈ I := fun i => by
      have h1 : |y i| < R := lt_of_le_of_lt (PiLp.norm_apply_le y i) hyn
      have h2 : |y i / (2 * S)| < R / (2 * S) := by
        rw [abs_div, abs_of_pos h2S]; exact div_lt_div_of_pos_right h1 h2S
      have h3 := abs_lt.mp h2
      have h4 := Int.le_ceil (R / (2 * S))
      refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, ?_⟩
      · simp only [N]; push_cast; linarith
      · have h5 : (⌊y i / (2 * S)⌋ : ℝ) < ((N : ℤ) : ℝ) := by
          have := Int.floor_le (y i / (2 * S)); simp only [N]; push_cast; linarith
        exact le_of_lt (by exact_mod_cast h5)
    let k : ℤ × ℤ × ℤ := (⌊y 0 / (2 * S)⌋, ⌊y 1 / (2 * S)⌋, ⌊y 2 / (2 * S)⌋)
    have hyk : y ∈ gridBox S k := by
      intro i; fin_cases i
      · exact hfl 0
      · exact hfl 1
      · exact hfl 2
    refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨?_, ⟨y, hyk, hy⟩⟩)) hyk
    exact Finset.mem_product.mpr ⟨hI 0, Finset.mem_product.mpr ⟨hI 1, hI 2⟩⟩
  have hinside : (⋃ k ∈ act, gridBox S k) ⊆ Metric.ball (0 : E) (R + 4 * S) := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨z, hzk, hzB⟩ := (Finset.mem_filter.mp hk).2
    have hz : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hzB
    have hd : ∀ i, (y i - z i) ^ 2 ≤ (2 * S) ^ 2 := fun i => by
      have h1 := hyk i
      have h2 := hzk i
      exact sq_le_sq' (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
    have hn : ‖y - z‖ ^ 2 < (4 * S) ^ 2 := by
      rw [norm_sq_coords]
      simp only [PiLp.sub_apply]
      nlinarith [hd 0, hd 1, hd 2]
    have hn' : ‖y - z‖ < 4 * S := lt_of_pow_lt_pow_left₀ 2 (by positivity) hn
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖y‖ = ‖z + (y - z)‖ := by congr 1; abel
      _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
      _ < R + 4 * S := add_lt_add hz hn'
  have hpos : 0 < (2 * S) ^ 3 := by positivity
  have hcount : (act.card : ℝ≥0∞) * ENNReal.ofReal ((2 * S) ^ 3) ≤
      volume (Metric.ball (0 : E) (R + 4 * S)) := by
    calc (act.card : ℝ≥0∞) * ENNReal.ofReal ((2 * S) ^ 3)
        = ∑ k ∈ act, volume (gridBox S k) := by simp [volume_gridBox hS]
      _ = volume (⋃ k ∈ act, gridBox S k) :=
          (measure_biUnion_finset ((pairwiseDisjoint_gridBox hS).subset (Set.subset_univ _))
            fun k _ => measurableSet_gridBox S k).symm
      _ ≤ _ := measure_mono hinside
  have hnum : volume (U ∩ Metric.ball (0 : E) R) ≤ (act.card : ℝ≥0∞) * ENNReal.ofReal B := by
    calc volume (U ∩ Metric.ball (0 : E) R) ≤ volume (⋃ k ∈ act, (U ∩ gridBox S k)) := by
          refine measure_mono ?_
          rintro y ⟨hyU, hyB⟩
          obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp (hcover hyB)
          exact Set.mem_biUnion hk ⟨hyU, hyk⟩
      _ ≤ ∑ k ∈ act, volume (U ∩ gridBox S k) := measure_biUnion_finset_le act _
      _ ≤ ∑ _k ∈ act, ENNReal.ofReal B := Finset.sum_le_sum fun k _ => hU k
      _ = _ := by simp
  have hne0 : ENNReal.ofReal ((2 * S) ^ 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hratio : volume (Metric.ball (0 : E) (R + 4 * S)) / volume (Metric.ball (0 : E) R) =
      ENNReal.ofReal ((1 + 4 * S / R) ^ 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three]
    have hp : 0 < π * 4 / 3 := by positivity
    rw [ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_div_of_pos (pow_pos hR 3)]
    congr 1; rw [← div_pow]; congr 1; field_simp
  calc volume (U ∩ Metric.ball (0 : E) R) / volume (Metric.ball (0 : E) R)
      ≤ ((act.card : ℝ≥0∞) * ENNReal.ofReal B) / volume (Metric.ball (0 : E) R) := by gcongr
    _ ≤ ((volume (Metric.ball (0 : E) (R + 4 * S)) / ENNReal.ofReal ((2 * S) ^ 3)) *
          ENNReal.ofReal B) / volume (Metric.ball (0 : E) R) := by
        gcongr
        exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr hcount
    _ = (volume (Metric.ball (0 : E) (R + 4 * S)) / volume (Metric.ball (0 : E) R)) *
          (ENNReal.ofReal B / ENNReal.ofReal ((2 * S) ^ 3)) := by
        simp only [div_eq_mul_inv]; ring
    _ = ENNReal.ofReal (B / (2 * S) ^ 3 * (1 + 4 * S / R) ^ 3) := by
        rw [hratio, ← ENNReal.ofReal_div_of_pos hpos, ← ENNReal.ofReal_mul (by positivity),
          mul_comm]

/-- **Density bound from a kernel.** -/
theorem deltaCong_le_of_kernel (hh : 0 ≤ h) (hra : 0 < ra) (hK : KernelWitness h ra Q Qhat) :
    deltaCong h ≤ ENNReal.ofReal (h * ra ^ 3 * Q 0 e3 e3 / (4 * Real.sqrt π)) := by
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hQ0 := kernel_origin_pos hh hra hK
  set C : ℝ := h * ra ^ 3 * Q 0 e3 e3 / (4 * Real.sqrt π) with hC
  unfold deltaCong
  refine iSup_le fun X => iSup_le fun hX => ?_
  have hS : ∀ S : ℝ, 0 < S →
      upperDensityCong h X ≤ ENNReal.ofReal (C * (1 + (h + 2) / S) ^ 3) := by
    intro S hS
    set B := Q 0 e3 e3 * (ra / Real.sqrt π) ^ 3 * (2 * S + 2 * (h + 2)) ^ 3 * (π * h / 4) with hB
    have hBC : B / (2 * S) ^ 3 = C * (1 + (h + 2) / S) ^ 3 := by
      have hpi : π = Real.sqrt π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
      have h1 : 2 * S + 2 * (h + 2) = 2 * S * (1 + (h + 2) / S) := by field_simp
      rw [hB, hC, h1, mul_pow (2 * S)]
      generalize (1 + (h + 2) / S) ^ 3 = z
      nth_rewrite 2 [hpi]
      field_simp
    have hev : (fun R : ℝ => volume ((⋃ p ∈ X, CylRot h p.1 p.2) ∩ Metric.ball (0 : E) R) /
        volume (Metric.ball (0 : E) R)) ≤ᶠ[atTop]
        fun R : ℝ => ENNReal.ofReal (B / (2 * S) ^ 3 * (1 + 4 * S / R) ^ 3) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact volume_ball_inter_le hS
        (fun k => cell_volume_bound hh hra hK hX hS k) hR
    have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (B / (2 * S) ^ 3 * (1 + 4 * S / R) ^ 3))
        atTop (nhds (ENNReal.ofReal (B / (2 * S) ^ 3))) := by
      have h1 : Tendsto (fun R : ℝ => 4 * S / R) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun R : ℝ => B / (2 * S) ^ 3 * (1 + 4 * S / R) ^ 3) atTop
          (nhds (B / (2 * S) ^ 3 * (1 + 0) ^ 3)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.add h1).pow 3)
      simp only [add_zero, one_pow, mul_one] at h2
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
    calc upperDensityCong h X ≤ _ := limsup_le_limsup hev
      _ = ENNReal.ofReal (B / (2 * S) ^ 3) := hlim.limsup_eq
      _ = _ := by rw [hBC]
  have hlim : Tendsto (fun S : ℝ => ENNReal.ofReal (C * (1 + (h + 2) / S) ^ 3)) atTop
      (nhds (ENNReal.ofReal C)) := by
    have h1 : Tendsto (fun S : ℝ => (h + 2) / S) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun S : ℝ => C * (1 + (h + 2) / S) ^ 3) atTop
        (nhds (C * (1 + 0) ^ 3)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.add h1).pow 3)
    simp only [add_zero, one_pow, mul_one] at h2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
  exact ge_of_tendsto hlim (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS'
    exact hS S hS')

end Bound

end CongruentCylinders
