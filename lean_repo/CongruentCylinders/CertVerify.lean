/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CongruentCylinders.PackingBound
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Hybrid certificate verifier for freely rotating finite 3D circular cylinders

A certificate consists of an integer kernel polynomial `Q` (in `s = ‖x‖²`, `p₁ = ⟪x,u⟫`,
`p₂ = ⟪x,v⟫`, `η = ⟪u,v⟫`) and lists of weighted quadratic forms (`Blk`) with positive semidefinite
integer Gram matrices:

* `Cert.okF`: the Fourier transform of `Q` is a nonnegative combination of the kernels
  `t^ε C_m(u,v) φ(t,⟪e,u⟫) φ(t,⟪e,v⟫)` (`m ≤ 4`);
* `Cert.okD`: dominance at frequency zero;
* `Cert.okFF`: `-Q` is a `D₄`-symmetric weighted sum of squares on the unbounded far-field region
  `‖x‖² ≥ 1 + h²`.

Combined with `bisector_shell_reduction` and the explicit contact-shell nonpositivity hypothesis
`BisectorShellNonpos (hn / hd) (fun s p₁ p₂ η => p4Ev s p₁ p₂ η C.Q)` (discharged independently on
the exact same rational polynomial `Q / Dc` by dual zero-trust verifiers), `deltaCong_le_of_cert`
certifies `deltaCong (hn / hd) ≤ U / 10⁹`.
-/

@[expose] public section

namespace CongruentCylinders

open Real
open scoped ENNReal BigOperators RealInnerProductSpace

/-! ## Blocks -/

/-- A weighted quadratic form `s · g · bᵀ W b`; `R` is a Cholesky-type factor certifying `W ⪰ 0`. -/
structure Blk where
  /-- Scalar multiplier. -/
  s : Nat
  /-- Selector of the multiplier polynomial. -/
  g : Nat
  /-- Basis polynomials. -/
  B : List SP
  /-- Scaling of `W` against `C • R Rᵀ`. -/
  S2 : Nat
  /-- Scaling of `R Rᵀ`. -/
  C : Nat
  /-- Integer Gram matrix. -/
  W : List (List SNat)
  /-- Integer factor, by rows; trailing zeros of a row are omitted. -/
  R : List (List SNat)

/-- The Gram matrix is certified positive semidefinite. The block is destructured once. -/
noncomputable def Blk.ok (b : Blk) : Bool :=
  Blk.rec (motive := fun _ => Bool) (fun _ _ _ S2 C W R => psdOK S2 C W R) b

/-- All Gram matrices are certified. -/
noncomputable def blksOK : List Blk → Bool
  | [] => true
  | b :: bs => if b.ok then blksOK bs else false

lemma blksOK_cons {b : Blk} {bs : List Blk} (h : blksOK (b :: bs) = true) :
    b.ok = true ∧ blksOK bs = true := by
  simpa only [blksOK, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] using h

lemma blksOK_append {bs cs : List Blk} (h₁ : blksOK bs = true) (h₂ : blksOK cs = true) :
    blksOK (bs ++ cs) = true := by
  induction bs with
  | nil => exact h₂
  | cons b bs ih =>
    obtain ⟨h, h'⟩ := blksOK_cons h₁
    simp only [List.cons_append, blksOK, h, ih h', ite_true]

lemma Blk.ok_psd {b : Blk} (h : b.ok = true) (x : Fin b.B.length → ℝ) :
    0 ≤ ∑ i : Fin b.B.length, ∑ j : Fin b.B.length, matEntry b.W i.val j.val * x i * x j := by
  exact psdOK_sound (C := b.C) (R := b.R) h x

/-- `∑ s · g · bᵀ W b`. -/
def blkSum (gs : Nat → SP) : List Blk → P4
  | [] => []
  | b :: bs => p4Add (mulTerm (.p b.s, 0, 0, 0, 0) (mulSP (gs b.g) (quadForm b.B b.W b.B)))
      (blkSum gs bs)

lemma tEv_const {A : Type*} [CommRing A] [Algebra ℝ A] (a b c d : A) (x : SNat) :
    tEv a b c d (x, 0, 0, 0, 0) = cEv x := by simp [tEv]

lemma blkSum_nonneg {gs : Nat → SP} {bs : List Blk} (h : blksOK bs = true) {a b c d : ℝ}
    (hg : ∀ i, 0 ≤ spEv a b c d (gs i)) : 0 ≤ p4Ev a b c d (blkSum gs bs) := by
  induction bs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := blksOK_cons h
    rw [blkSum, p4Ev_add, p4Ev_mulTerm, p4Ev_mulSP, tEv_const, cEv_real,
      p4Ev_quadForm x.B _ rfl a b c d x.W x.B _ rfl]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hg _) (x.ok_psd h1 _))) (ih h2)

/-! ## Sparse arithmetic for multiplier polynomials -/

def spMul (S T : SP) : SP := toSP (mulSP S (insSP T []))

def spScale (c : SNat) (S : SP) : SP := mapSP (fun t => (sNatMul c t.1, t.2)) S

section

variable (a b c d : ℝ)

lemma spEv_spMul (S T : SP) : spEv a b c d (spMul S T) = spEv a b c d S * spEv a b c d T := by
  rw [spMul, spEv_toSP, p4Ev_mulSP, p4Ev_insSP, p4Ev_nil, add_zero]

lemma spEv_spScale (x : SNat) (S : SP) :
    spEv a b c d (spScale x S) = x.toReal * spEv a b c d S := by
  induction S with
  | nil => simp [spScale, mapSP, spEv]
  | cons t ts ih =>
    rw [spScale] at ih ⊢
    simp only [mapSP, spEv, ih, tEv, cEv_mul, cEv_real]
    ring

end

/-! ## Positive definite kernels -/

/-- `η - z₁ z₂`. -/
def cpS : SP := [(.p 1, 0, 0, 0, 1), (.m 1, 0, 1, 1, 0)]

/-- `(1 - z₁²)(1 - z₂²)`. -/
def rrS : SP := [(.p 1, 0, 0, 0, 0), (.m 1, 0, 2, 0, 0), (.m 1, 0, 0, 2, 0), (.p 1, 0, 2, 2, 0)]

/-- The azimuthal kernels `C_m(u,v) = Re (ζ_u^m conj(ζ_v)^m)` as polynomials in `z₁, z₂, η`. -/
def azim : Nat → SP
  | 0 => [(.p 1, 0, 0, 0, 0)]
  | 1 => cpS
  | 2 => spScale (.p 2) (spMul cpS cpS) ++ spScale (.m 1) rrS
  | 3 => spScale (.p 4) (spMul cpS (spMul cpS cpS)) ++ spScale (.m 3) (spMul cpS rrS)
  | 4 => spScale (.p 8) (spMul (spMul cpS cpS) (spMul cpS cpS)) ++
      (spScale (.m 8) (spMul (spMul cpS cpS) rrS) ++ spMul rrS rrS)
  | _ => []

/-- Real and imaginary parts of `(x + i y)^m`. -/
def harm : Nat → Bool → ℝ → ℝ → ℝ
  | 0, true, _, _ => 1
  | 0, false, _, _ => 0
  | m + 1, true, x, y => harm m true x y * x - harm m false x y * y
  | m + 1, false, x, y => harm m true x y * y + harm m false x y * x

lemma azim_eval {m : Nat} (hm : m ≤ 4) (t : ℝ) {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₁ : x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 = 1) (h₂ : x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2 = 1) :
    spEv t z₁ z₂ (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) (azim m) =
      harm m true x₁ y₁ * harm m true x₂ y₂ + harm m false x₁ y₁ * harm m false x₂ y₂ := by
  have hcp : spEv t z₁ z₂ (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) cpS = x₁ * x₂ + y₁ * y₂ := by
    simp [cpS, spEv, tEv, cEv, SNat.toReal]
  have hrr : spEv t z₁ z₂ (x₁ * x₂ + y₁ * y₂ + z₁ * z₂) rrS =
      (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
    have e1 : x₁ ^ 2 + y₁ ^ 2 = 1 - z₁ ^ 2 := by linarith
    have e2 : x₂ ^ 2 + y₂ ^ 2 = 1 - z₂ ^ 2 := by linarith
    rw [e1, e2]
    simp [rrS, spEv, tEv, cEv, SNat.toReal]
    ring
  match m, hm with
  | 0, _ => simp [azim, harm, spEv, tEv, cEv, SNat.toReal]
  | 1, _ => simp only [azim, harm, hcp]; ring
  | 2, _ =>
    simp only [azim, harm, spEv_append, spEv_spScale, spEv_spMul, hcp, hrr, SNat.toReal]
    push_cast; ring
  | 3, _ =>
    simp only [azim, harm, spEv_append, spEv_spScale, spEv_spMul, hcp, hrr, SNat.toReal]
    push_cast; ring
  | 4, _ =>
    simp only [azim, harm, spEv_append, spEv_spScale, spEv_spMul, hcp, hrr, SNat.toReal]
    push_cast; ring

/-- Keep the variables `(t, z)` as `(a, b)`. -/
def leftT (t : Term) : Term := (t.1, t.2.1, t.2.2.1, 0, 0)

/-- Move the variables `(t, z)` to `(a, c)`. -/
def rightT (t : Term) : Term := (t.1, t.2.1, 0, t.2.2.1, 0)

def mapB (f : Term → Term) : List SP → List SP
  | [] => []
  | S :: Ss => mapSP f S :: mapB f Ss

lemma mapB_length (f : Term → Term) (B : List SP) : (mapB f B).length = B.length := by
  induction B with
  | nil => rfl
  | cons S Ss ih => simp [mapB, ih]

lemma mapB_getD (f : Term → Term) (B : List SP) (i : Nat) :
    (mapB f B).getD i [] = mapSP f (B.getD i []) := by
  induction B generalizing i with
  | nil => simp [mapB, mapSP]
  | cons S Ss ih =>
    cases i with
    | zero => simp [mapB]
    | succ i => simpa [mapB] using ih i

/-- Value of a two-variable basis polynomial `φ(t, z)`. -/
noncomputable def phiVal (B : List SP) (i : Nat) (t z : ℝ) : ℝ :=
  spEv t z 1 1 (mapSP leftT (B.getD i []))

lemma bVal_left (B : List SP) (i : Nat) (t z₁ z₂ η : ℝ) :
    bVal (mapB leftT B) t z₁ z₂ η i = phiVal B i t z₁ := by
  rw [bVal, mapB_getD, phiVal]
  generalize B.getD i [] = S
  induction S with
  | nil => rfl
  | cons s ss ih => simp only [mapSP, spEv, ih]; simp [tEv, leftT]

lemma bVal_right (B : List SP) (i : Nat) (t z₁ z₂ η : ℝ) :
    bVal (mapB rightT B) t z₁ z₂ η i = phiVal B i t z₂ := by
  rw [bVal, mapB_getD, phiVal]
  generalize B.getD i [] = S
  induction S with
  | nil => rfl
  | cons s ss ih => simp only [mapSP, spEv, ih]; simp [tEv, leftT, rightT]

/-- Multiplier of a kernel block with selector `g = 2 m + ε`: `t^ε C_m`. -/
def kerMul (g : Nat) : SP := spMul [(.p 1, g % 2, 0, 0, 0)] (azim (g / 2))

/-- Sum of kernel blocks, as a polynomial in `(t, z₁, z₂, η)`. -/
def kerSum : List Blk → P4
  | [] => []
  | b :: bs => p4Add (mulTerm (.p b.s, 0, 0, 0, 0) (mulSP (kerMul b.g)
      (quadForm (mapB rightT b.B) b.W (mapB leftT b.B)))) (kerSum bs)

/-- Selectors stay within the supported azimuthal orders. -/
def kerSelOK : List Blk → Bool
  | [] => true
  | b :: bs => if Nat.ble b.g 9 then kerSelOK bs else false

/-- Kernel blocks are positive definite functions of the axis. -/
theorem kerSum_psd {ι : Type*} {bs : List Blk} (h : blksOK bs = true) (hs : kerSelOK bs = true)
    {t : ℝ} (ht : 0 ≤ t) (A : Finset ι) (r x y z : ι → ℝ)
    (hu : ∀ p ∈ A, x p ^ 2 + y p ^ 2 + z p ^ 2 = 1) :
    0 ≤ ∑ p ∈ A, ∑ q ∈ A, r p * r q *
      p4Ev t (z p) (z q) (x p * x q + y p * y q + z p * z q) (kerSum bs) := by
  induction bs with
  | nil => simp [kerSum, p4Ev_nil]
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := blksOK_cons h
    simp only [kerSelOK, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq,
      Nat.ble_eq] at hs
    have ih' := ih h2 hs.2
    let n := b.B.length
    let m := b.g / 2
    have hm : m ≤ 4 := by simp only [m]; omega
    let Y : Bool → Fin n → ℝ := fun σ i =>
      ∑ p ∈ A, r p * harm m σ (x p) (y p) * phiVal b.B i.val t (z p)
    have hY : ∀ σ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, matEntry b.W i.val j.val * Y σ i * Y σ j :=
      fun σ => b.ok_psd h1 (Y σ)
    have hexp : ∀ σ, ∑ i : Fin n, ∑ j : Fin n, matEntry b.W i.val j.val * Y σ i * Y σ j =
        ∑ p ∈ A, ∑ q ∈ A, r p * r q * (harm m σ (x p) (y p) * harm m σ (x q) (y q)) *
          ∑ i : Fin n, ∑ j : Fin n, matEntry b.W i.val j.val * phiVal b.B i.val t (z p) *
            phiVal b.B j.val t (z q) := by
      intro σ
      simp only [Y, Finset.mul_sum, Finset.sum_mul]
      calc _ = ∑ i : Fin n, ∑ q ∈ A, ∑ p ∈ A, ∑ j : Fin n, _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ q ∈ A, ∑ p ∈ A, ∑ i : Fin n, ∑ j : Fin n, _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
    have hblock : ∀ p ∈ A, ∀ q ∈ A,
        p4Ev t (z p) (z q) (x p * x q + y p * y q + z p * z q) (kerSum (b :: bs)) =
        (b.s : ℝ) * t ^ (b.g % 2) *
          ((harm m true (x p) (y p) * harm m true (x q) (y q) +
            harm m false (x p) (y p) * harm m false (x q) (y q)) *
          ∑ i : Fin n, ∑ j : Fin n, matEntry b.W i.val j.val * phiVal b.B i.val t (z p) *
            phiVal b.B j.val t (z q)) +
        p4Ev t (z p) (z q) (x p * x q + y p * y q + z p * z q) (kerSum bs) := by
      intro p hp q hq
      rw [kerSum, p4Ev_add, p4Ev_mulTerm, p4Ev_mulSP, tEv_const, cEv_real,
        p4Ev_quadForm _ n (mapB_length _ _) _ _ _ _ b.W _ n (mapB_length _ _), kerMul, spEv_spMul,
        azim_eval hm t (hu p hp) (hu q hq)]
      simp only [bVal_left, bVal_right]
      simp [spEv, tEv, cEv, SNat.toReal]
      ring
    have hpos : 0 ≤ (b.s : ℝ) * t ^ (b.g % 2) := by positivity
    have hsum := add_nonneg (mul_nonneg hpos (add_nonneg (hY true) (hY false))) ih'
    rw [hexp, hexp] at hsum
    refine hsum.trans_eq ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hblock p hp q hq]
    ring

/-! ## Rational shift and far-field chart multipliers -/

/-- Exact integer polynomial `rd^k · P(u + rn / rd, p₁, p₂, η)` for `P` of `s`-degree `≤ k`. -/
def substShift (rn rd : Nat) : Nat → P4 → P4
  | _, [] => []
  | 0, r :: _ => [r]
  | k + 1, r :: rs =>
      let q := substShift rn rd k rs
      p4Add (mulTerm (.p (rd ^ (k + 1)), 0, 0, 0, 0) [r])
        (p4Add (mulTerm (.p rn, 0, 0, 0, 0) q) (mulTerm (.p rd, 1, 0, 0, 0) q))

lemma p4Ev_substShift (a b c d : ℝ) {rn rd : Nat} (hrd : (rd : ℝ) ≠ 0) :
    ∀ (k : Nat) (P : P4), P.length ≤ k + 1 →
      p4Ev a b c d (substShift rn rd k P) =
        (rd : ℝ) ^ k * p4Ev (a + (rn : ℝ) / rd) b c d P
  | _, [], _ => by simp [substShift, p4Ev_nil]
  | 0, r :: rs, hlen => by
      have h0 : rs.length = 0 := by simp only [List.length_cons] at hlen; omega
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero h0
      subst hrs
      simp [substShift, p4Ev, evL]
  | k + 1, r :: rs, hlen => by
      have hlen' : rs.length ≤ k + 1 := by simp only [List.length_cons] at hlen; omega
      rw [substShift, p4Ev_add, p4Ev_add, p4Ev_mulTerm, p4Ev_mulTerm, p4Ev_mulTerm,
        p4Ev_substShift a b c d hrd k rs hlen']
      simp only [p4Ev, evL, tEv, cEv_real, SNat.toReal, pow_zero, pow_one, mul_one, Nat.cast_pow]
      field_simp
      ring

/-- Far-field multipliers on `s = us + r2n / r2d`, cleared by `r2d`:
`0`: `1`, `1`: `us`, `2`: `1 - η²`,
`3`: `(r2d * us + r2n) * (1 - η²) - r2d * (p₁² + p₂² - 2 η p₁ p₂)`,
`4`: `r2d * us + r2n - r2d * p₁²`. -/
def mulFF (r2n r2d : Nat) : Nat → SP
  | 0 => [(.p 1, 0, 0, 0, 0)]
  | 1 => [(.p 1, 1, 0, 0, 0)]
  | 2 => [(.p 1, 0, 0, 0, 0), (.m 1, 0, 0, 0, 2)]
  | 3 => [(.p r2d, 1, 0, 0, 0), (.m r2d, 1, 0, 0, 2), (.p r2n, 0, 0, 0, 0),
      (.m r2n, 0, 0, 0, 2), (.m r2d, 0, 2, 0, 0), (.m r2d, 0, 0, 2, 0),
      (.p (2 * r2d), 0, 1, 1, 1)]
  | 4 => [(.p r2d, 1, 0, 0, 0), (.p r2n, 0, 0, 0, 0), (.m r2d, 0, 2, 0, 0)]
  | _ => []

lemma mulFF_nonneg {r2n r2d : Nat} (hr2d : 0 < r2d) {us p₁ p₂ η : ℝ}
    (hc : FarFieldChart ((r2n : ℝ) / r2d) us p₁ p₂ η) (i : Nat) :
    0 ≤ spEv us p₁ p₂ η (mulFF r2n r2d i) := by
  obtain ⟨h0, h1, h2, _, h4⟩ := hc
  have hd : (0 : ℝ) < r2d := Nat.cast_pos.mpr hr2d
  match i with
  | 0 => simp [mulFF, spEv, tEv, cEv, SNat.toReal]
  | 1 => simpa [mulFF, spEv, tEv, cEv, SNat.toReal] using h0
  | 2 =>
    have : spEv us p₁ p₂ η (mulFF r2n r2d 2) = 1 - η ^ 2 := by
      simp [mulFF, spEv, tEv, cEv, SNat.toReal]; ring
    rw [this]; exact h1
  | 3 =>
    have : spEv us p₁ p₂ η (mulFF r2n r2d 3) =
        (r2d : ℝ) * ((us + (r2n : ℝ) / r2d) * (1 - η ^ 2) - (p₁ ^ 2 + p₂ ^ 2 - 2 * η * p₁ * p₂)) := by
      simp only [mulFF, spEv, tEv, cEv_real, SNat.toReal, Nat.cast_mul, Nat.cast_ofNat]
      field_simp; ring
    rw [this]; exact mul_nonneg hd.le h4
  | 4 =>
    have : spEv us p₁ p₂ η (mulFF r2n r2d 4) = (r2d : ℝ) * ((us + (r2n : ℝ) / r2d) - p₁ ^ 2) := by
      simp only [mulFF, spEv, tEv, cEv_real, SNat.toReal]
      field_simp; ring
    rw [this]; exact mul_nonneg hd.le h2
  | _ + 5 => exact le_rfl

lemma farFieldChart_symm {R2 us p₁ p₂ η : ℝ} (h : FarFieldChart R2 us p₁ p₂ η) :
    FarFieldChart R2 us p₂ p₁ η ∧ FarFieldChart R2 us (-p₁) (-p₂) η ∧
      FarFieldChart R2 us (-p₁) p₂ (-η) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨⟨h0, h1, h3, h2, by linarith⟩, ⟨h0, h1, by linarith, by linarith, by linarith⟩,
    ⟨h0, by linarith, by linarith, h3, by linarith⟩⟩

/-! ## Symmetries -/

/-- `p₁ ↔ p₂`. -/
def swT (t : Term) : Term := (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)

/-- `(p₁, p₂) ↦ (-p₁, -p₂)`. -/
def fxT (t : Term) : Term :=
  (if (t.2.2.1 + t.2.2.2.1) % 2 = 0 then t.1 else sNatNeg t.1, t.2)

/-- `(p₁, η) ↦ (-p₁, -η)`. -/
def fuT (t : Term) : Term :=
  (if (t.2.2.1 + t.2.2.2.2) % 2 = 0 then t.1 else sNatNeg t.1, t.2)

lemma neg_one_pow_sign (n : ℕ) (x : SNat) :
    (if n % 2 = 0 then x else sNatNeg x).toReal = (-1 : ℝ) ^ n * x.toReal := by
  split_ifs with h
  · rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]
  · rw [(Nat.odd_iff.mpr (by omega) : Odd n).neg_one_pow, sNatNeg_toReal]; ring

section Symm

variable (a b c d : ℝ)

lemma tEv_swT (t : Term) : tEv a b c d (swT t) = tEv a c b d t := by
  simp only [tEv, swT]; ring

lemma tEv_fxT (t : Term) : tEv a b c d (fxT t) = tEv a (-b) (-c) d t := by
  simp only [tEv, fxT, cEv_real, neg_one_pow_sign, pow_add]
  rw [neg_pow b, neg_pow c]; ring

lemma tEv_fuT (t : Term) : tEv a b c d (fuT t) = tEv a (-b) c (-d) t := by
  simp only [tEv, fuT, cEv_real, neg_one_pow_sign, pow_add]
  rw [neg_pow b, neg_pow d]; ring

end Symm

/-- Both `(p₁, η)` and `(p₂, η)` occur with even total degree. -/
def parityOK (t : Term) : Bool :=
  Nat.beq ((t.2.2.1 + t.2.2.2.2) % 2) 0 && Nat.beq ((t.2.2.2.1 + t.2.2.2.2) % 2) 0

/-- `Q` is even in each axis and symmetric under exchange. -/
def symmOK (Q : P4) : Bool :=
  allSP parityOK (toSP Q) && p4Eq (insSP (mapSP swT (toSP Q)) []) Q

lemma allSP_cons {p : Term → Bool} {t : Term} {ts : SP} (h : allSP p (t :: ts) = true) :
    p t = true ∧ allSP p ts = true := by
  simpa only [allSP, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] using h

lemma parity_flips {S : SP} (h : allSP parityOK S = true) (s p₁ p₂ η : ℝ) :
    spEv s (-p₁) p₂ (-η) S = spEv s p₁ p₂ η S ∧ spEv s p₁ (-p₂) (-η) S = spEv s p₁ p₂ η S := by
  induction S with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := allSP_cons h
    obtain ⟨i1, i2⟩ := ih h2
    simp only [parityOK, Bool.and_eq_true, Nat.beq_eq] at h1
    have e1 := (Nat.even_iff.mpr h1.1).neg_one_pow (α := ℝ)
    have e2 := (Nat.even_iff.mpr h1.2).neg_one_pow (α := ℝ)
    rw [pow_add] at e1 e2
    constructor
    · rw [spEv, spEv, i1]
      simp only [tEv]
      rw [neg_pow p₁, neg_pow η]
      linear_combination (cEv t.1 * s ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2.1 *
        η ^ t.2.2.2.2) * e1
    · rw [spEv, spEv, i2]
      simp only [tEv]
      rw [neg_pow p₂, neg_pow η]
      linear_combination (cEv t.1 * s ^ t.2.1 * p₁ ^ t.2.2.1 * p₂ ^ t.2.2.2.1 *
        η ^ t.2.2.2.2) * e2

lemma symmOK_props {Q : P4} (hQ : symmOK Q = true) :
    (∀ s p₁ p₂ η : ℝ, p4Ev s p₂ p₁ η Q = p4Ev s p₁ p₂ η Q) ∧
    (∀ s p₁ p₂ η : ℝ, p4Ev s (-p₁) (-p₂) η Q = p4Ev s p₁ p₂ η Q) ∧
    (∀ s p₁ p₂ η : ℝ, p4Ev s (-p₁) p₂ (-η) Q = p4Ev s p₁ p₂ η Q) := by
  simp only [symmOK, Bool.and_eq_true] at hQ
  have fl := fun (s p₁ p₂ η : ℝ) => parity_flips hQ.1 s p₁ p₂ η
  simp only [spEv_toSP] at fl
  have sw : ∀ s p₁ p₂ η : ℝ, p4Ev s p₂ p₁ η Q = p4Ev s p₁ p₂ η Q := by
    intro s p₁ p₂ η
    have h1 := p4Ev_eq s p₁ p₂ η _ _ hQ.2
    rwa [p4Ev_insSP, p4Ev_nil, add_zero, spEv_mapSP s p₁ p₂ η (tEv_swT s p₁ p₂ η),
      spEv_toSP] at h1
  have f1 : ∀ s p₁ p₂ η : ℝ, p4Ev s (-p₁) p₂ (-η) Q = p4Ev s p₁ p₂ η Q :=
    fun s a b c => (fl s a b c).1
  have f2 : ∀ s p₁ p₂ η : ℝ, p4Ev s p₁ (-p₂) (-η) Q = p4Ev s p₁ p₂ η Q :=
    fun s a b c => (fl s a b c).2
  have f3 : ∀ s p₁ p₂ η : ℝ, p4Ev s (-p₁) (-p₂) η Q = p4Ev s p₁ p₂ η Q := fun s a b c => by
    have h1 := f1 s a (-b) (-c)
    rw [neg_neg] at h1
    rw [h1, f2]
  exact ⟨sw, f3, f1⟩

/-! ## Polar form of the Fourier transform -/

/-- Substitute `s = t`, `pᵢ = √t zᵢ`; valid when the degree in `(p₁, p₂)` is even. -/
def polarT (t : Term) : Term :=
  (t.1, t.2.1 + (t.2.2.1 + t.2.2.2.1) / 2, t.2.2.1, t.2.2.2.1, t.2.2.2.2)

def evenOK (t : Term) : Bool := Nat.beq ((t.2.2.1 + t.2.2.2.1) % 2) 0

lemma polar_eval {S : SP} (h : allSP evenOK S = true) (ρ z₁ z₂ η : ℝ) :
    spEv (ρ ^ 2) z₁ z₂ η (mapSP polarT S) = spEv (ρ ^ 2) (ρ * z₁) (ρ * z₂) η S := by
  induction S with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := allSP_cons h
    simp only [evenOK, Nat.beq_eq] at h1
    rw [mapSP, spEv, spEv, ih h2]
    congr 1
    simp only [tEv, polarT]
    have e : (ρ ^ 2) ^ ((t.2.2.1 + t.2.2.2.1) / 2) = ρ ^ t.2.2.1 * ρ ^ t.2.2.2.1 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [pow_add, e, mul_pow, mul_pow]
    ring

/-- Restriction to `s = p₁ = p₂ = 0`. -/
def atZero : P4 → P4
  | ((r :: _) :: _) :: _ => [[[r]]]
  | _ => []

lemma atZero_eval (P : P4) (a b c d : ℝ) : p4Ev a b c d (atZero P) = p4Ev 0 0 0 d P := by
  match P with
  | [] => rfl
  | [] :: _ => simp [atZero, p4Ev, evL]
  | ([] :: _) :: _ => simp [atZero, p4Ev, evL]
  | ((_ :: _) :: _) :: _ => simp [atZero, p4Ev, evL]

/-- Value of a univariate coefficient list at `1`. -/
def sumRow : P1 → SNat
  | [] => .p 0
  | x :: xs => sNatAdd x (sumRow xs)

lemma sumRow_eval (r : P1) : (sumRow r).toReal = evL (cEv : SNat → ℝ) 1 r := by
  induction r with
  | nil => simp [sumRow, evL, SNat.toReal]
  | cons x xs ih => rw [sumRow, sNatAdd_toReal, ih, evL, one_mul, cEv_real]

/-- Value at `s = p₁ = p₂ = 0`, `η = 1`. -/
def originVal : P4 → SNat
  | ((r :: _) :: _) :: _ => sumRow r
  | _ => .p 0

lemma originVal_eval (P : P4) : p4Ev 0 0 0 (1 : ℝ) P = (originVal P).toReal := by
  match P with
  | [] => simp [originVal, p4Ev_nil, SNat.toReal]
  | [] :: _ => simp [originVal, p4Ev, evL, SNat.toReal]
  | ([] :: _) :: _ => simp [originVal, p4Ev, evL, SNat.toReal]
  | ((r :: _) :: _) :: _ => simp [originVal, p4Ev, evL, sumRow_eval]

/-! ## Certificates -/

/-- Exact certificate for `deltaCong (hn / hd) ≤ U / 10⁹`. The kernel is
`(Q / Dc) exp(-(rn/rd)² ‖x‖²)`. -/
structure Cert where
  /-- Numerator and denominator of cylinder height `h = hn / hd`. -/
  hn : Nat
  hd : Nat
  /-- Numerator and denominator of `√a`. -/
  rn : Nat
  rd : Nat
  /-- Common denominator of the kernel coefficients. -/
  Dc : Nat
  /-- Bound on half the spatial degree of `Q`. -/
  M : Nat
  /-- Value of `Q` at the origin with equal axes. -/
  p0 : Nat
  /-- Integer kernel polynomial. -/
  Q : P4
  /-- Fourier blocks and their common multiplier. -/
  mF : Nat
  F : List Blk
  /-- Frequency-zero blocks and their common multiplier. -/
  mD : Nat
  D : List Blk
  /-- Far-field SOS blocks (`‖x‖² ≥ 1 + h²`) and their common multiplier. -/
  mFF : Nat
  FF : List Blk

namespace Cert

variable (C : Cert)

/-- Integer Fourier transform, over the denominator `Dc (4 rn²)^M`. -/
def hat : P4 := kernelHat (C.rn * C.rn) (C.rd * C.rd) C.M C.Q

/-- Positivity of parameters, degrees, symmetry and origin value. -/
def okP : Bool :=
  (Nat.blt 0 C.hn && Nat.blt 0 C.hd && Nat.blt 0 C.rn && Nat.blt 0 C.rd &&
    Nat.blt 0 C.Dc && Nat.blt 0 C.mF && Nat.blt 0 C.mD && Nat.blt 0 C.mFF) &&
  (allSP (termDegOK C.M) (toSP C.Q) && Nat.ble C.Q.length (C.M + 1) &&
    symmOK C.Q && sNatEqVal (originVal C.Q) (.p C.p0))

/-- Fourier identity. -/
def okF : Bool :=
  kerSelOK C.F && allSP evenOK (toSP C.hat) &&
    p4Eq (insSP (mapSP polarT (toSP (mulTerm (.p C.mF, 0, 0, 0, 0) C.hat))) []) (kerSum C.F) &&
    allSP evenOK (toSP (mulTerm (.p C.mF, 0, 0, 0, 0) C.hat))

/-- Frequency-zero identity. -/
def okD : Bool :=
  kerSelOK C.D && p4Eq (mulTerm (.p C.mD, 0, 0, 0, 0)
    (p4Ins (.m (C.Dc * (4 * (C.rn * C.rn)) ^ C.M), 0, 0, 0, 0) (atZero C.hat))) (kerSum C.D)

/-- Far-field SOS identity on `s = us + (hd² + hn²) / hd²`. -/
def okFF : Bool :=
  let r2n := C.hd * C.hd + C.hn * C.hn
  let r2d := C.hd * C.hd
  p4Eq (mulTerm (.m C.mFF, 0, 0, 0, 0) (substShift r2n r2d C.M C.Q))
    (symStep swT (symStep fxT (symStep fuT (blkSum (mulFF r2n r2d) C.FF))))

/-- Final numerical inequality `((hn * rn^3 * p0) / (4 * hd * rd^3 * Dc * √π)) ≤ U / 10⁹`. -/
def okU (U : Nat) : Bool :=
  let N := C.hn * C.rn ^ 3 * C.p0
  let D := 4 * C.hd * C.rd ^ 3 * C.Dc
  Nat.ble (N * N * 1000000000000000000 * 100000000000000000000)
    (U * U * D * D * 314159265358979323846)

end Cert

section Final

variable {C : Cert}

lemma Cert.okP_spec (h : C.okP = true) :
    (0 < C.hn ∧ 0 < C.hd ∧ 0 < C.rn ∧ 0 < C.rd ∧ 0 < C.Dc ∧ 0 < C.mF ∧ 0 < C.mD ∧ 0 < C.mFF) ∧
    allSP (termDegOK C.M) (toSP C.Q) = true ∧ C.Q.length ≤ C.M + 1 ∧
    symmOK C.Q = true ∧ sNatEqVal (originVal C.Q) (.p C.p0) = true := by
  simp only [Cert.okP, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  tauto

/-- Far-field nonpositivity on `‖x‖² ≥ 1 + (hn / hd)²`. -/
theorem Cert.farfield_nonpos (hP : C.okP = true) (bFF : blksOK C.FF = true) (hFF : C.okFF = true)
    (x : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hs : 1 + ((C.hn : ℝ) / C.hd) ^ 2 ≤ ‖x‖ ^ 2) :
    p4Ev (‖x‖ ^ 2) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ C.Q ≤ 0 := by
  obtain ⟨⟨-, hhd, -, -, -, -, -, hmFF⟩, -, hlen, -, -⟩ := Cert.okP_spec hP
  set r2n : Nat := C.hd * C.hd + C.hn * C.hn
  set r2d : Nat := C.hd * C.hd
  have hr2d : 0 < r2d := Nat.mul_pos hhd hhd
  have hr2d_pos : (0 : ℝ) < r2d := Nat.cast_pos.mpr hr2d
  have hR2 : ((r2n : ℝ) / r2d) = 1 + ((C.hn : ℝ) / C.hd) ^ 2 := by
    have hhd' : (C.hd : ℝ) ≠ 0 := (Nat.cast_pos.mpr hhd).ne'
    simp only [r2n, r2d, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hs' : ((r2n : ℝ) / r2d) ≤ ‖x‖ ^ 2 := by rwa [hR2]
  have hc := farFieldChart_of_norm_sq x hu hv hs'
  set us : ℝ := ‖x‖ ^ 2 - (r2n : ℝ) / r2d
  have key : ∀ q₁ q₂ θ, FarFieldChart ((r2n : ℝ) / r2d) us q₁ q₂ θ →
      0 ≤ p4Ev us q₁ q₂ θ (blkSum (mulFF r2n r2d) C.FF) :=
    fun q₁ q₂ θ h => blkSum_nonneg bFF (mulFF_nonneg hr2d h)
  have k1 : ∀ q₁ q₂ θ, FarFieldChart ((r2n : ℝ) / r2d) us q₁ q₂ θ →
      0 ≤ p4Ev us q₁ q₂ θ (symStep fuT (blkSum (mulFF r2n r2d) C.FF)) := fun q₁ q₂ θ h => by
    rw [p4Ev_symStep us q₁ q₂ θ (tEv_fuT us q₁ q₂ θ)]
    exact add_nonneg (key _ _ _ h) (key _ _ _ (farFieldChart_symm h).2.2)
  have k2 : ∀ q₁ q₂ θ, FarFieldChart ((r2n : ℝ) / r2d) us q₁ q₂ θ →
      0 ≤ p4Ev us q₁ q₂ θ (symStep fxT (symStep fuT (blkSum (mulFF r2n r2d) C.FF))) :=
    fun q₁ q₂ θ h => by
      rw [p4Ev_symStep us q₁ q₂ θ (tEv_fxT us q₁ q₂ θ)]
      exact add_nonneg (k1 _ _ _ h) (k1 _ _ _ (farFieldChart_symm h).2.1)
  have hrhs : 0 ≤ p4Ev us ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫
      (symStep swT (symStep fxT (symStep fuT (blkSum (mulFF r2n r2d) C.FF)))) := by
    rw [p4Ev_symStep us ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ (tEv_swT us ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫)]
    exact add_nonneg (k2 _ _ _ hc) (k2 _ _ _ (farFieldChart_symm hc).1)
  have heq := p4Ev_eq us ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ _ _ hFF
  rw [p4Ev_mulTerm, tEv_const, cEv_real, SNat.toReal_m,
    p4Ev_substShift us ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ hr2d_pos.ne' C.M C.Q hlen] at heq
  have hus : us + (r2n : ℝ) / r2d = ‖x‖ ^ 2 := by simp only [us]; ring
  rw [hus] at heq
  have hpos_fac : 0 < (C.mFF : ℝ) * (r2d : ℝ) ^ C.M := by
    have : (0 : ℝ) < C.mFF := Nat.cast_pos.mpr hmFF
    positivity
  have hneg : 0 ≤ -((C.mFF : ℝ) * (r2d : ℝ) ^ C.M) * p4Ev (‖x‖ ^ 2) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ C.Q := by
    linarith [heq, hrhs]
  by_contra hgt
  push Not at hgt
  nlinarith

/-- Global exterior nonpositivity from Far-Field SOS (`‖x‖² ≥ 1 + h²`) plus the bisector
contact-shell hypothesis (`‖x‖² ≤ 1 + h²`). -/
theorem Cert.exterior (hP : C.okP = true) (bFF : blksOK C.FF = true) (hFF : C.okFF = true)
    (hshell : BisectorShellNonpos ((C.hn : ℝ) / C.hd) (fun s p₁ p₂ η => p4Ev s p₁ p₂ η C.Q))
    (x : E) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : Disjoint (interior (CylRot ((C.hn : ℝ) / C.hd) x u))
      (interior (CylRot ((C.hn : ℝ) / C.hd) 0 v))) :
    p4Ev (‖x‖ ^ 2) ⟪x, u⟫ ⟪x, v⟫ ⟪u, v⟫ C.Q ≤ 0 := by
  obtain ⟨-, -, -, hsym, -⟩ := Cert.okP_spec hP
  obtain ⟨hsw, hfx, hfu⟩ := symmOK_props hsym
  by_cases hfar : 1 + ((C.hn : ℝ) / C.hd) ^ 2 ≤ ‖x‖ ^ 2
  · exact Cert.farfield_nonpos hP bFF hFF x hu hv hfar
  · exact bisector_shell_reduction hsw hfx hfu hshell hu hv (le_of_not_ge hfar) hd

/-- Positive semidefiniteness of the certified Fourier transform. -/
theorem Cert.fourier_psd (hP : C.okP = true) (bF : blksOK C.F = true) (hF : C.okF = true)
    (w : Fin 3 → ℝ) (A : Finset (E × E)) (r : E × E → ℝ) (hA : ∀ p ∈ A, ‖p.2‖ = 1) :
    0 ≤ ∑ p ∈ A, ∑ q ∈ A, r p * r q * kernelVal C.hat p.2 q.2 ⟪p.2, q.2⟫ w := by
  obtain ⟨⟨-, -, -, -, -, mF, -⟩, -⟩ := Cert.okP_spec hP
  have hmF : (0 : ℝ) < C.mF := Nat.cast_pos.mpr mF
  simp only [Cert.okF, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨hsel, -⟩, heq⟩, heven⟩ := hF
  let W : E := WithLp.toLp 2 w
  obtain ⟨T, hT⟩ : ∃ T : E ≃ₗᵢ[ℝ] E, W = ‖W‖ • T e3 := by
    by_cases h0 : W = 0
    · exact ⟨LinearIsometryEquiv.refl ℝ E, by rw [h0, norm_zero, zero_smul]⟩
    · have hn : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      obtain ⟨T, hT⟩ := exists_isometry_e3 (u := ‖W‖⁻¹ • W) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      exact ⟨T, by rw [hT, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  have hWn : ‖W‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := norm_sq_coords W
  have hWu : ∀ u : E, u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = ‖W‖ * (T.symm u) 2 := by
    intro u
    have h1 : ⟪u, W⟫ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := inner_coords u W
    rw [← h1]
    conv_lhs => rw [hT]
    rw [real_inner_smul_right, ← T.symm.inner_map_map u (T e3), T.symm_apply_apply, inner_coords]
    simp [e3]
  have hη : ∀ u v : E, ⟪u, v⟫ = (T.symm u) 0 * (T.symm v) 0 + (T.symm u) 1 * (T.symm v) 1 +
      (T.symm u) 2 * (T.symm v) 2 := fun u v => by
    rw [← inner_coords, T.symm.inner_map_map]
  have hval : ∀ u v : E, (C.mF : ℝ) * kernelVal C.hat u v ⟪u, v⟫ w =
      p4Ev (‖W‖ ^ 2) ((T.symm u) 2) ((T.symm v) 2)
        ((T.symm u) 0 * (T.symm v) 0 + (T.symm u) 1 * (T.symm v) 1 +
          (T.symm u) 2 * (T.symm v) 2) (kerSum C.F) := by
    intro u v
    rw [← p4Ev_eq _ _ _ _ _ _ heq, p4Ev_insSP, p4Ev_nil, add_zero, polar_eval heven, spEv_toSP,
      p4Ev_mulTerm, tEv_const, cEv_real, SNat.toReal_p, ← hη, kernelVal, hWu u, hWu v, hWn]
  have hpsd := kerSum_psd bF hsel (sq_nonneg ‖W‖) A r (fun p => (T.symm p.2) 0)
    (fun p => (T.symm p.2) 1) (fun p => (T.symm p.2) 2) (fun p hp => by
      rw [← norm_sq_coords, T.symm.norm_map, hA p hp, one_pow])
  simp only [← hval] at hpsd
  have hfac : ∑ p ∈ A, ∑ q ∈ A, r p * r q * ((C.mF : ℝ) *
      kernelVal C.hat p.2 q.2 ⟪p.2, q.2⟫ w) =
      (C.mF : ℝ) * ∑ p ∈ A, ∑ q ∈ A, r p * r q * kernelVal C.hat p.2 q.2 ⟪p.2, q.2⟫ w := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hfac] at hpsd
  exact nonneg_of_mul_nonneg_right hpsd hmF

/-- Dominance at frequency zero. -/
theorem Cert.dc_dominance (hP : C.okP = true) (bD : blksOK C.D = true) (hD : C.okD = true)
    (A : Finset (E × E)) (hA : ∀ p ∈ A, ‖p.2‖ = 1) :
    0 ≤ ∑ p ∈ A, ∑ q ∈ A, (kernelVal C.hat p.2 q.2 ⟪p.2, q.2⟫ 0 -
      (C.Dc : ℝ) * (4 * ((C.rn * C.rn : ℕ) : ℝ)) ^ C.M) := by
  obtain ⟨⟨-, -, -, -, -, -, mD, -⟩, -⟩ := Cert.okP_spec hP
  have hmD : (0 : ℝ) < C.mD := Nat.cast_pos.mpr mD
  simp only [Cert.okD, Bool.and_eq_true] at hD
  obtain ⟨hsel, heq⟩ := hD
  have hval : ∀ u v : E, (C.mD : ℝ) * (kernelVal C.hat u v ⟪u, v⟫ 0 -
      (C.Dc : ℝ) * (4 * ((C.rn * C.rn : ℕ) : ℝ)) ^ C.M) =
      p4Ev 0 (u 2) (v 2) (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) (kerSum C.D) := by
    intro u v
    rw [← p4Ev_eq _ _ _ _ _ _ heq, p4Ev_mulTerm, tEv_const, cEv_real, SNat.toReal_p, p4Ev_ins,
      tEv_const, cEv_real, SNat.toReal_m, atZero_eval, ← inner_coords, kernelVal]
    simp only [Pi.zero_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    push_cast
    ring
  have hpsd := kerSum_psd bD hsel le_rfl A (fun _ => 1) (fun p => p.2 0)
    (fun p => p.2 1) (fun p => p.2 2) (fun p hp => by
      rw [← norm_sq_coords, hA p hp, one_pow])
  simp only [← hval, one_mul] at hpsd
  simp_rw [← Finset.mul_sum] at hpsd
  exact nonneg_of_mul_nonneg_right hpsd hmD

/-- Exact `Nat` bound bridge using Mathlib's `Real.pi_gt_d20`. -/
theorem ofReal_div_sqrt_pi_le {C_num C_den U_num : Nat} (hCd : 0 < C_den)
    (hineq : C_num * C_num * 1000000000000000000 * 100000000000000000000 ≤
             U_num * U_num * C_den * C_den * 314159265358979323846) :
    ENNReal.ofReal (((C_num : ℝ) / (C_den : ℝ)) / Real.sqrt Real.pi) ≤ (U_num : ℝ≥0∞) / 1000000000 := by
  have hpi : (314159265358979323846 : ℝ) / 100000000000000000000 < Real.pi := by
    have := Real.pi_gt_d20
    linarith
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hCd_pos : (0 : ℝ) < (C_den : ℝ) := Nat.cast_pos.mpr hCd
  have hineqR : (C_num : ℝ) ^ 2 * (1000000000 : ℝ) ^ 2 * 100000000000000000000 ≤
      (U_num : ℝ) ^ 2 * (C_den : ℝ) ^ 2 * 314159265358979323846 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hineq
    push_cast at h
    nlinarith
  have hsq : ((C_num : ℝ) / (C_den : ℝ)) ^ 2 ≤ ((U_num : ℝ) / 1000000000) ^ 2 * Real.pi := by
    have h1 : ((C_num : ℝ) / (C_den : ℝ)) ^ 2 ≤
        ((U_num : ℝ) / 1000000000) ^ 2 * (314159265358979323846 / 100000000000000000000) := by
      rw [div_pow, div_pow, div_le_iff₀ (pow_pos hCd_pos 2)]
      have h10 : (0 : ℝ) < (1000000000 : ℝ) ^ 2 * 100000000000000000000 := by positivity
      calc (C_num : ℝ) ^ 2
          = ((C_num : ℝ) ^ 2 * (1000000000 : ℝ) ^ 2 * 100000000000000000000) /
              ((1000000000 : ℝ) ^ 2 * 100000000000000000000) := by field_simp
        _ ≤ ((U_num : ℝ) ^ 2 * (C_den : ℝ) ^ 2 * 314159265358979323846) /
              ((1000000000 : ℝ) ^ 2 * 100000000000000000000) := div_le_div_of_nonneg_right hineqR h10.le
        _ = (U_num : ℝ) ^ 2 / 1000000000 ^ 2 * (314159265358979323846 / 100000000000000000000) *
              (C_den : ℝ) ^ 2 := by ring
    have h2 : 0 ≤ ((U_num : ℝ) / 1000000000) ^ 2 := by positivity
    nlinarith
  have hle : ((C_num : ℝ) / (C_den : ℝ)) / Real.sqrt Real.pi ≤ (U_num : ℝ) / 1000000000 := by
    rw [div_le_iff₀ hsqrt_pos]
    have hsq' : ((C_num : ℝ) / (C_den : ℝ)) ^ 2 ≤ ((U_num : ℝ) / 1000000000 * Real.sqrt Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]; exact hsq
    nlinarith [div_nonneg (Nat.cast_nonneg C_num) (le_of_lt hCd_pos),
      mul_nonneg (div_nonneg (Nat.cast_nonneg U_num) (by norm_num : (0 : ℝ) ≤ 1000000000)) (le_of_lt hsqrt_pos)]
  calc ENNReal.ofReal (((C_num : ℝ) / (C_den : ℝ)) / Real.sqrt Real.pi)
      ≤ ENNReal.ofReal ((U_num : ℝ) / 1000000000) := ENNReal.ofReal_le_ofReal hle
    _ = (U_num : ℝ≥0∞) / 1000000000 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

/-- **Main hybrid verifier theorem.** All Fourier PSD, DC dominance, and Far-Field Putinar SOS
hypotheses are exact `Nat` Boolean checks; only `BisectorShellNonpos` on the compact contact
shell `‖x‖² ≤ 1 + h²` enters as an explicit real hypothesis. -/
theorem deltaCong_le_of_cert (C : Cert) (U : Nat) (hP : C.okP = true)
    (bF : blksOK C.F = true) (bD : blksOK C.D = true) (bFF : blksOK C.FF = true)
    (hF : C.okF = true) (hD : C.okD = true) (hFF : C.okFF = true) (hU : C.okU U = true)
    (hshell : BisectorShellNonpos ((C.hn : ℝ) / C.hd) (fun s p₁ p₂ η => p4Ev s p₁ p₂ η C.Q)) :
    deltaCong ((C.hn : ℝ) / C.hd) ≤ (U : ℝ≥0∞) / 1000000000 := by
  obtain ⟨⟨hhn, hhd, hrn, hrd, hDc, -⟩, hdeg, -, -, horig⟩ := Cert.okP_spec hP
  have hhd' : (0 : ℝ) < C.hd := Nat.cast_pos.mpr hhd
  have hrn' : (0 : ℝ) < C.rn := Nat.cast_pos.mpr hrn
  have hrd' : (0 : ℝ) < C.rd := Nat.cast_pos.mpr hrd
  have hDc' : (0 : ℝ) < C.Dc := Nat.cast_pos.mpr hDc
  set ra : ℝ := (C.rn : ℝ) / C.rd with hra_def
  have hra : 0 < ra := div_pos hrn' hrd'
  have ha : ((C.rn * C.rn : ℕ) : ℝ) / ((C.rd * C.rd : ℕ) : ℝ) = ra ^ 2 := by
    rw [hra_def]; push_cast; rw [div_pow]; ring
  have hsa : Real.sqrt (ra ^ 2) = ra := Real.sqrt_sq hra.le
  have hspi : Real.sqrt (π / ra ^ 2) = Real.sqrt π / ra := by
    rw [Real.sqrt_div Real.pi_pos.le, hsa]
  set K : ℝ := (C.Dc : ℝ) * (4 * ((C.rn * C.rn : ℕ) : ℝ)) ^ C.M with hK
  have hKpos : 0 < K := by
    have : (0 : ℝ) < ((C.rn * C.rn : ℕ) : ℝ) := by push_cast; positivity
    positivity
  have hwit : KernelWitness ((C.hn : ℝ) / C.hd) ra
      (fun x u v => kernelVal C.Q u v ⟪u, v⟫ x / C.Dc)
      (fun x u v => kernelVal C.hat u v ⟪u, v⟫ x / K) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv
      have cu : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
        rw [← inner_coords, real_inner_self_eq_norm_sq, hu, one_pow]
      have cv : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
        rw [← inner_coords, real_inner_self_eq_norm_sq, hv, one_pow]
      have h := (poissonPair_kernel (Nat.mul_pos hrn hrn) (Nat.mul_pos hrd hrd) cu cv
        (inner_coords u v).symm C.Q hdeg).const_mul ((C.Dc : ℝ)⁻¹)
      rw [ha, hsa, hspi] at h
      convert h using 1
      · ext x; ring
      · ext ξ
        rw [hK, Cert.hat]
        have h4 : (4 * ((C.rn * C.rn : ℕ) : ℝ)) ^ C.M ≠ 0 := by
          have : (0 : ℝ) < ((C.rn * C.rn : ℕ) : ℝ) := by push_cast; positivity
          positivity
        field_simp
    · intro w A r hA
      have h := div_nonneg (Cert.fourier_psd hP bF hF w A r hA) hKpos.le
      refine h.trans_eq ?_
      simp_rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    · intro A hA
      have h := div_nonneg (Cert.dc_dominance hP bD hD A hA) hKpos.le
      refine h.trans_eq ?_
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [sub_div, div_self hKpos.ne']
    · intro x u v hu hv hd
      refine div_nonpos_of_nonpos_of_nonneg ?_ hDc'.le
      have h := Cert.exterior hP bFF hFF hshell x hu hv hd
      rw [norm_sq_coords, real_inner_comm u x, real_inner_comm v x, inner_coords u x,
        inner_coords v x] at h
      exact h
    · intro u hu
      simp only [kernelVal, Pi.zero_apply, real_inner_self_eq_norm_sq, hu, norm_e3]
      simp
  have hmain := deltaCong_le_of_kernel (by positivity) hra hwit
  have hQ0 : kernelVal C.Q e3 e3 ⟪e3, e3⟫ 0 = C.p0 := by
    have h := originVal_eval C.Q
    rw [sNatEqVal_sound _ _ horig, SNat.toReal_p] at h
    rw [← h, kernelVal, real_inner_self_eq_norm_sq, norm_e3]
    simp
  refine hmain.trans ?_
  have hCd : 0 < 4 * C.hd * C.rd ^ 3 * C.Dc := by positivity
  have hfin := ofReal_div_sqrt_pi_le (C_num := C.hn * C.rn ^ 3 * C.p0)
    (U_num := U) hCd (Nat.ble_eq.mp hU)
  refine le_trans (le_of_eq ?_) hfin
  congr 1
  rw [hQ0, hra_def]
  have hsp : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  field_simp

end Final


/-! ## Exact rational monomial-list bridge (`evalMonoList` ↔ `P4`) -/

def intToSNat (z : ℤ) : SNat :=
  if z ≥ 0 then .p z.toNat else .m (-z).toNat

lemma intToSNat_toReal (z : ℤ) : (intToSNat z).toReal = (z : ℝ) := by
  unfold intToSNat
  split_ifs with h
  · rw [SNat.toReal_p]; exact_mod_cast Int.toNat_of_nonneg h
  · rw [SNat.toReal_m]
    have h2 : 0 ≤ -z := by omega
    have h3 : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg h2
    have h4 : (((-z).toNat : ℕ) : ℝ) = (-z : ℤ) := by exact_mod_cast h3
    push_cast at h4; linarith

/-- Check that every denominator divides `Dc` and is positive. -/
def monoListDivOK (Dc : Nat) : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (_, den, _, _, _, _) :: rest =>
      (Nat.blt 0 den && Nat.beq (Dc % den) 0) && monoListDivOK Dc rest

/-- Exact `P4` representation of `2 * Dc * evalMonoList L`. -/
def monoListToP4 (Dc : Nat) : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) → P4
  | [] => []
  | (num, den, k, i₁, i₂, j) :: rest =>
      let coeff := intToSNat (num * ((Dc / den : ℕ) : ℤ))
      p4Ins (coeff, k, i₁, i₂, j) (p4Ins (coeff, k, i₂, i₁, j) (monoListToP4 Dc rest))

lemma p4Ev_monoListToP4 (Dc : Nat) (s p₁ p₂ η : ℝ) :
    ∀ L : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ), monoListDivOK Dc L = true →
      p4Ev s p₁ p₂ η (monoListToP4 Dc L) = 2 * (Dc : ℝ) * evalMonoList L s p₁ p₂ η
  | [], _ => by simp [monoListToP4, evalMonoList, p4Ev_nil]
  | (num, den, k, i₁, i₂, j) :: rest, hok => by
      simp only [monoListDivOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hok
      obtain ⟨⟨hden_pos, hmod⟩, hrest⟩ := hok
      have hdiv : den * (Dc / den) = Dc := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hden_ne : (den : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden_pos).ne'
      have hDc_eq : ((Dc / den : ℕ) : ℝ) = (Dc : ℝ) / (den : ℝ) := by
        have h1 : (den : ℝ) * ((Dc / den : ℕ) : ℝ) = (Dc : ℝ) := by exact_mod_cast hdiv
        field_simp; linarith
      rw [monoListToP4, p4Ev_ins, p4Ev_ins, p4Ev_monoListToP4 Dc s p₁ p₂ η rest hrest]
      simp only [evalMonoList, List.foldr_cons, tEv, cEv_real, intToSNat_toReal, Int.cast_mul,
        Int.cast_natCast, hDc_eq]
      ring

/-- Bridge from `BisectorShellNonpos h (evalMonoList L)` to `BisectorShellNonpos h (p4Ev · C.Q)`
via one exact `Nat` kernel equality check. -/
lemma bisectorShellNonpos_of_monoList {h : ℝ} {C : Cert} {L : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hDc : 0 < C.Dc) (hdiv : monoListDivOK C.Dc L = true)
    (heq : p4Eq (mulTerm (.p 2, 0, 0, 0, 0) C.Q) (monoListToP4 C.Dc L) = true)
    (hshell : BisectorShellNonpos h (evalMonoList L)) :
    BisectorShellNonpos h (fun s p₁ p₂ η => p4Ev s p₁ p₂ η C.Q) := by
  intro x₁ x₂ x₃ t hx₁ hx₂ hx₃ ht₀ ht₁
  dsimp only
  intro hs hd
  have hq := hshell x₁ x₂ x₃ t hx₁ hx₂ hx₃ ht₀ ht₁ hs hd
  have h1 := p4Ev_eq (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) (x₁ * (2 * t / (1 + t ^ 2)) + x₃ * ((1 - t ^ 2) / (1 + t ^ 2)))
    (-x₁ * (2 * t / (1 + t ^ 2)) + x₃ * ((1 - t ^ 2) / (1 + t ^ 2)))
    (((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - (2 * t / (1 + t ^ 2)) ^ 2) _ _ heq
  rw [p4Ev_mulTerm, tEv_const, cEv_real, SNat.toReal_p, p4Ev_monoListToP4 C.Dc _ _ _ _ L hdiv] at h1
  have hDc' : (0 : ℝ) < C.Dc := Nat.cast_pos.mpr hDc
  nlinarith

end CongruentCylinders
