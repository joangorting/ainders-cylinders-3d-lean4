/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CongruentCylinders.Defs
public import CongruentCylinders.KernelFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The Cohn–Elkies inequality for oriented bodies

Finite periodic version: `A` is a finite set of (centre, axis) pairs, repeated along `L ℤ³`.
-/

@[expose] public section

namespace CongruentCylinders

open Real
open scoped BigOperators

lemma phase_sub (L : ℝ) (x y : Fin 3 → ℝ) (m : ℤ × ℤ × ℤ) :
    phase L (fun i => x i - y i) m = phase L x m - phase L y m := by
  simp only [phase]; ring

/-- **Cohn–Elkies inequality for oriented bodies in a periodic box.** `F u v` is the kernel for
axes `u`, `v` and `G u v` its Fourier transform. -/
theorem cohn_elkies_congruent {F G : E → E → (Fin 3 → ℝ) → ℝ} {L c F0 : ℝ} (hL : 0 < L)
    (A : Finset (E × E))
    (hP : ∀ p ∈ A, ∀ q ∈ A, PoissonPair (F p.2 q.2) (G p.2 q.2))
    (hpsd : ∀ (ξ : Fin 3 → ℝ) (r : E × E → ℝ),
      0 ≤ ∑ p ∈ A, ∑ q ∈ A, r p * r q * G p.2 q.2 ξ)
    (hdc : c * (A.card : ℝ) ^ 2 ≤ ∑ p ∈ A, ∑ q ∈ A, G p.2 q.2 0)
    (hneg : ∀ p ∈ A, ∀ q ∈ A, ∀ n : ℤ × ℤ × ℤ, (p ≠ q ∨ n ≠ (0, 0, 0)) →
      F p.2 q.2 (fun i => (p.1 i - q.1 i) + L * intVec n i) ≤ 0)
    (hdiag : ∀ p ∈ A, F p.2 p.2 0 = F0) :
    c * (A.card : ℝ) ^ 2 ≤ L ^ 3 * ((A.card : ℝ) * F0) := by
  classical
  -- the dual sum
  let D : E × E → E × E → ℤ × ℤ × ℤ → ℝ := fun p q m =>
    G p.2 q.2 (fun i => intVec m i / L) * Real.cos (phase L (fun i => p.1 i - q.1 i) m)
  have hD : ∀ p ∈ A, ∀ q ∈ A, Summable (D p q) := fun p hp q hq =>
    (hP p hp q hq).summable_cos hL _
  have hDsum : Summable fun m => ∑ p ∈ A, ∑ q ∈ A, D p q m :=
    summable_sum fun p hp => summable_sum fun q hq => hD p hp q hq
  have hDnn : ∀ m, 0 ≤ ∑ p ∈ A, ∑ q ∈ A, D p q m := by
    intro m
    have h1 := hpsd (fun i => intVec m i / L) (fun p => Real.cos (phase L p.1 m))
    have h2 := hpsd (fun i => intVec m i / L) (fun p => Real.sin (phase L p.1 m))
    have h3 := add_nonneg h1 h2
    rw [← Finset.sum_add_distrib] at h3
    refine h3.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [D]
    rw [phase_sub, Real.cos_sub]
    ring
  have hD0 : c * (A.card : ℝ) ^ 2 ≤ ∑' m, ∑ p ∈ A, ∑ q ∈ A, D p q m := by
    refine le_trans ?_ (hDsum.le_tsum (0, 0, 0) fun m _ => hDnn m)
    refine hdc.trans_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
    have hz : (fun i : Fin 3 => intVec (0, 0, 0) i / L) = 0 := by
      ext i; fin_cases i <;> simp
    simp only [D, hz]
    simp [phase]
  -- the primal sum
  have hprimal : ∀ p ∈ A, ∀ q ∈ A, 1 / L ^ 3 * ∑' m, D p q m ≤ if p = q then F0 else 0 := by
    intro p hp q hq
    obtain ⟨hs, -, heq⟩ := hP p hp q hq L hL (fun i => p.1 i - q.1 i)
    rw [← heq]
    split_ifs with hpq
    · subst hpq
      have hz : (fun i : Fin 3 => (p.1 i - p.1 i) + L * intVec (0, 0, 0) i) = 0 := by
        ext i; fin_cases i <;> simp
      have hle : ∀ n : ℤ × ℤ × ℤ, F p.2 p.2 (fun i => (p.1 i - p.1 i) + L * intVec n i) ≤
          if n = (0, 0, 0) then F0 else 0 := by
        intro n
        split_ifs with hn
        · rw [hn, hz, hdiag p hp]
        · exact hneg p hp p hq n (Or.inr hn)
      have hs0 : Summable fun n : ℤ × ℤ × ℤ => if n = (0, 0, 0) then F0 else 0 :=
        summable_of_ne_finset_zero (s := {(0, 0, 0)}) fun n hn => by
          rw [Finset.mem_singleton] at hn
          simp [hn]
      refine (hs.tsum_le_tsum hle hs0).trans_eq ?_
      rw [tsum_ite_eq]
    · exact (hs.tsum_le_tsum (fun n => hneg p hp q hq n (Or.inl hpq)) summable_zero).trans_eq
        tsum_zero
  have hswap : ∑' m, ∑ p ∈ A, ∑ q ∈ A, D p q m = ∑ p ∈ A, ∑ q ∈ A, ∑' m, D p q m := by
    rw [Summable.tsum_finsetSum fun p hp => summable_sum fun q hq => hD p hp q hq]
    exact Finset.sum_congr rfl fun p hp => Summable.tsum_finsetSum fun q hq => hD p hp q hq
  have hL3 : 0 < L ^ 3 := by positivity
  have htot : 1 / L ^ 3 * ∑' m, ∑ p ∈ A, ∑ q ∈ A, D p q m ≤ (A.card : ℝ) * F0 := by
    rw [hswap, Finset.mul_sum]
    calc ∑ p ∈ A, 1 / L ^ 3 * ∑ q ∈ A, ∑' m, D p q m
        ≤ ∑ p ∈ A, ∑ q ∈ A, (if p = q then F0 else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun q hq => hprimal p hp q hq
      _ = (A.card : ℝ) * F0 := by
          rw [Finset.sum_congr rfl fun p hp => by rw [Finset.sum_ite_eq A p,
            ite_eq_left_of_eq_true _ _ (eq_true hp)]]
          simp
  calc c * (A.card : ℝ) ^ 2 ≤ ∑' m, ∑ p ∈ A, ∑ q ∈ A, D p q m := hD0
    _ = L ^ 3 * (1 / L ^ 3 * ∑' m, ∑ p ∈ A, ∑ q ∈ A, D p q m) := by field_simp
    _ ≤ L ^ 3 * ((A.card : ℝ) * F0) := mul_le_mul_of_nonneg_left htot hL3.le

end CongruentCylinders
