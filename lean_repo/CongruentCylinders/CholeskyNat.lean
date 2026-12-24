/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact `Nat` Cholesky + diagonal-dominance test for positive semidefiniteness

`psdOK S2 C W R` certifies that the symmetric integer matrix `W` is positive semidefinite: with `R`
the (unpadded, lower triangular) list of factor rows, `E = S2 • W - C • R Rᵀ` is diagonally dominant.
`psdOK_sound` is the resulting statement about the real quadratic form.

The test peels off the first row and column of `W` at each step, so it reads each off-diagonal pair
once, computes one dot product for it, and checks symmetry on the way. The absolute values of the
off-diagonal residuals are charged to both rows (`off` holds the charges on the remaining rows).

The checker is written with explicit recursors, which the kernel evaluates with far fewer unfoldings
than compiled structural recursion. It uses only `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.ble`,
`Nat.blt` and `Nat.beq` on literals.
-/

@[expose] public section

namespace CongruentCylinders

open scoped BigOperators

/-- Sign-magnitude natural number: `p n` represents `+n`, `m n` represents `-n`. -/
inductive SNat
  | p (n : Nat)
  | m (n : Nat)
  deriving DecidableEq

/-- Real interpretation of `SNat`. -/
def SNat.toReal : SNat → ℝ
  | .p n => (n : ℝ)
  | .m n => -(n : ℝ)

/-- Integer interpretation of `SNat`. -/
def SNat.toInt : SNat → ℤ
  | .p n => (n : ℤ)
  | .m n => -(n : ℤ)

lemma SNat.toReal_eq_intCast (x : SNat) : x.toReal = (x.toInt : ℝ) := by
  cases x <;> simp [SNat.toReal, SNat.toInt]

/-- Pure GMP-`Nat` signed dot product returning `(pos, neg)` with `pos - neg = ∑ x_k * y_k`. -/
@[inline] def dotSNat : List SNat → List SNat → Nat → Nat → Nat × Nat
  | [], _, pos, neg => (pos, neg)
  | _, [], pos, neg => (pos, neg)
  | .p a :: xs, .p b :: ys, pos, neg => dotSNat xs ys (Nat.add pos (Nat.mul a b)) neg
  | .m a :: xs, .m b :: ys, pos, neg => dotSNat xs ys (Nat.add pos (Nat.mul a b)) neg
  | .p a :: xs, .m b :: ys, pos, neg => dotSNat xs ys pos (Nat.add neg (Nat.mul a b))
  | .m a :: xs, .p b :: ys, pos, neg => dotSNat xs ys pos (Nat.add neg (Nat.mul a b))

/-- Real dot product of two `List SNat` (zero-padded beyond the shorter list). -/
def dotReal : List SNat → List SNat → ℝ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x.toReal * y.toReal + dotReal xs ys

lemma dotSNat_spec : ∀ (xs ys : List SNat) (pos neg : Nat),
    let res := dotSNat xs ys pos neg
    (res.1 : ℝ) - (res.2 : ℝ) = ((pos : ℝ) - (neg : ℝ)) + dotReal xs ys
  | [], _, pos, neg => by simp [dotSNat, dotReal]
  | _ :: _, [], pos, neg => by simp [dotSNat, dotReal]
  | .p a :: xs, .p b :: ys, pos, neg => by
    have ih := dotSNat_spec xs ys (Nat.add pos (Nat.mul a b)) neg
    simp only [dotSNat, dotReal, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at ih ⊢
    linarith
  | .m a :: xs, .m b :: ys, pos, neg => by
    have ih := dotSNat_spec xs ys (Nat.add pos (Nat.mul a b)) neg
    simp only [dotSNat, dotReal, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at ih ⊢
    linarith
  | .p a :: xs, .m b :: ys, pos, neg => by
    have ih := dotSNat_spec xs ys pos (Nat.add neg (Nat.mul a b))
    simp only [dotSNat, dotReal, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at ih ⊢
    linarith
  | .m a :: xs, .p b :: ys, pos, neg => by
    have ih := dotSNat_spec xs ys pos (Nat.add neg (Nat.mul a b))
    simp only [dotSNat, dotReal, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at ih ⊢
    linarith

lemma dotReal_comm : ∀ (xs ys : List SNat), dotReal xs ys = dotReal ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp only [dotReal, mul_comm, dotReal_comm xs ys]

/-- Entry access on `List SNat`, returning `0` out of bounds. -/
def getSNatR (row : List SNat) (k : Nat) : ℝ :=
  match row[k]? with
  | some x => x.toReal
  | none => 0

lemma dotReal_eq_sum_fin : ∀ (xs ys : List SNat) (m : Nat),
    xs.length ≤ m →
    dotReal xs ys = ∑ k : Fin m, getSNatR xs k.val * getSNatR ys k.val
  | [], ys, m, _ => by
    simp [dotReal, getSNatR]
  | x :: xs, [], m, _ => by
    simp [dotReal, getSNatR]
  | x :: xs, y :: ys, 0, hlen => by simp at hlen
  | x :: xs, y :: ys, m + 1, hlen => by
    have hlen' : xs.length ≤ m := Nat.le_of_succ_le_succ hlen
    rw [Fin.sum_univ_succ]
    simp only [dotReal, getSNatR, Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ,
      List.getElem?_cons_succ]
    congr 1
    exact dotReal_eq_sum_fin xs ys m hlen'

/-- Entry `(i, j)` of a matrix given by rows, `0` out of bounds. -/
def matEntry (W : List (List SNat)) (i j : Nat) : ℝ :=
  match W[i]? with
  | some row => getSNatR row j
  | none => 0

/-! ## The checker -/

/-- Structural equality on `SNat`. -/
noncomputable def SNat.beq (x y : SNat) : Bool :=
  SNat.rec (fun a => SNat.rec (fun b => Nat.beq a b) (fun _ => false) y)
    (fun a => SNat.rec (fun _ => false) (fun b => Nat.beq a b) y) x

lemma SNat.beq_sound {x y : SNat} (h : SNat.beq x y = true) : x = y := by
  cases x <;> cases y <;> simp_all [SNat.beq]

/-- `dotSNat`, by explicit recursors. -/
noncomputable def dotK (xs : List SNat) : List SNat → Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => List SNat → Nat → Nat → Nat × Nat)
    (fun _ pos neg => (pos, neg))
    (fun x _ ih ys pos neg =>
      List.rec (motive := fun _ => Nat × Nat) (pos, neg)
        (fun y yt _ =>
          SNat.rec (motive := fun _ => Nat × Nat)
            (fun a => SNat.rec (motive := fun _ => Nat × Nat)
              (fun b => ih yt (Nat.add pos (Nat.mul a b)) neg)
              (fun b => ih yt pos (Nat.add neg (Nat.mul a b))) y)
            (fun a => SNat.rec (motive := fun _ => Nat × Nat)
              (fun b => ih yt pos (Nat.add neg (Nat.mul a b)))
              (fun b => ih yt (Nat.add pos (Nat.mul a b)) neg) y) x) ys) xs

lemma dotK_eq : ∀ (xs ys : List SNat) (pos neg : Nat), dotK xs ys pos neg = dotSNat xs ys pos neg
  | [], _, _, _ => by simp [dotK, dotSNat]
  | _ :: _, [], _, _ => by simp [dotK, dotSNat]
  | .p _ :: xs, .p _ :: ys, _, _ => dotK_eq xs ys _ _
  | .p _ :: xs, .m _ :: ys, _, _ => dotK_eq xs ys _ _
  | .m _ :: xs, .p _ :: ys, _, _ => dotK_eq xs ys _ _
  | .m _ :: xs, .m _ :: ys, _, _ => dotK_eq xs ys _ _

lemma dotK_spec (xs ys : List SNat) :
    ((dotK xs ys 0 0).1 : ℝ) - ((dotK xs ys 0 0).2 : ℝ) = dotReal xs ys := by
  have h := dotSNat_spec xs ys 0 0
  simp only [Nat.cast_zero, sub_self, zero_add] at h
  rw [dotK_eq, h]

/-- `|a - b|` by truncated subtraction. -/
def distK (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

lemma distK_cast (a b : Nat) : ((distK a b : Nat) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · have h0 : a - b = 0 := by omega
    have h1 : (a : ℝ) ≤ b := Nat.cast_le.mpr h
    simp only [distK, Nat.add_eq, Nat.sub_eq, h0, zero_add, Nat.cast_sub h]
    rw [abs_of_nonpos (by linarith)]
    ring
  · have h0 : b - a = 0 := by omega
    have h1 : (b : ℝ) ≤ a := Nat.cast_le.mpr h
    simp only [distK, Nat.add_eq, Nat.sub_eq, h0, add_zero, Nat.cast_sub h]
    rw [abs_of_nonneg (by linarith)]

/-- `|S2 · w - C · (x · y)|`. -/
noncomputable def resK (S2 C : Nat) (w : SNat) (x y : List SNat) : Nat :=
  Prod.rec (motive := fun _ => Nat) (fun dp dn =>
    SNat.rec (motive := fun _ => Nat) (fun a => distK (Nat.add (Nat.mul S2 a) (Nat.mul C dn)) (Nat.mul C dp))
      (fun a => distK (Nat.mul C dn) (Nat.add (Nat.mul S2 a) (Nat.mul C dp))) w) (dotK x y 0 0)

lemma resK_cast (S2 C : Nat) (w : SNat) (x y : List SNat) :
    ((resK S2 C w x y : Nat) : ℝ) = |(S2 : ℝ) * w.toReal - C * dotReal x y| := by
  rw [← dotK_spec]
  cases w <;> simp only [resK, distK_cast, SNat.toReal, Nat.add_eq, Nat.mul_eq, Nat.cast_add,
    Nat.cast_mul] <;> congr 1 <;> ring

/-- Process the first row against the remaining ones. `wt` is the rest of the first row of `W`,
`ws` the remaining rows (whose heads must agree with `wt`), `rs` the remaining factor rows, `off` the
charges on the remaining rows and `acc` the charge on the first row. The continuation receives the
remaining rows without their heads and the updated charges. -/
noncomputable def rowK (S2 C : Nat) (r : List SNat) (rs : List (List SNat)) :
    List SNat → List (List SNat) → List Nat → Nat →
      (List (List SNat) → List Nat → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => List SNat → List (List SNat) → List Nat → Nat →
      (List (List SNat) → List Nat → Nat → Bool) → Bool)
    (fun wt ws off acc K =>
      List.rec (motive := fun _ => Bool)
        (List.rec (motive := fun _ => Bool)
          (List.rec (motive := fun _ => Bool) (K [] [] acc) (fun _ _ _ => false) off)
          (fun _ _ _ => false) ws)
        (fun _ _ _ => false) wt)
    (fun r' _ ih wt ws off acc K =>
      List.rec (motive := fun _ => Bool) false
        (fun w wt _ => List.rec (motive := fun _ => Bool) false
          (fun row ws _ => List.rec (motive := fun _ => Bool) false
            (fun h t _ => List.rec (motive := fun _ => Bool) false
              (fun o off _ => Bool.rec (motive := fun _ => Bool) false
                (ih wt ws off (Nat.add acc (resK S2 C w r r'))
                  (fun T O a => K (t :: T) (Nat.add o (resK S2 C w r r') :: O) a))
                (SNat.beq w h)) off) row) ws) wt) rs

/-- Peel off rows of `W` and `R`; `off` holds the charges from rows already treated. -/
noncomputable def psdK (S2 C : Nat) (rs : List (List SNat)) :
    List (List SNat) → List Nat → Bool :=
  List.rec (motive := fun _ => List (List SNat) → List Nat → Bool)
    (fun ws off => List.rec (motive := fun _ => Bool)
      (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) off) (fun _ _ _ => false) ws)
    (fun r rs ih ws off => List.rec (motive := fun _ => Bool) false
      (fun row ws _ => List.rec (motive := fun _ => Bool) false
        (fun w wt _ => List.rec (motive := fun _ => Bool) false
          (fun o off _ => SNat.rec (motive := fun _ => Bool)
            (fun a => Prod.rec (motive := fun _ => Bool) (fun dp dn =>
              rowK S2 C r rs wt ws off (Nat.add o (Nat.mul C dp)) (fun T O acc =>
                Bool.rec (motive := fun _ => Bool) false (ih T O)
                  (Nat.ble acc (Nat.add (Nat.mul S2 a) (Nat.mul C dn))))) (dotK r r 0 0))
            (fun _ => false) w) off) row) ws) rs

/-- One zero for every row. -/
noncomputable def zerosK (rs : List (List SNat)) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun _ _ ih => 0 :: ih) rs

/-- `W` is symmetric and `S2 • W - C • R Rᵀ` is diagonally dominant, with `S2 > 0`. -/
noncomputable def psdOK (S2 C : Nat) (W R : List (List SNat)) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (psdK S2 C R W (zerosK R)) (Nat.blt 0 S2)

/-! ## Soundness -/

/-- `∑ i, x i * v i`, truncated to the shorter list. -/
def linL : List SNat → List ℝ → ℝ
  | x :: xs, v :: vs => x.toReal * v + linL xs vs
  | _, _ => 0

/-- `∑ i, u i * (row i of W) · v`. -/
def bilL : List (List SNat) → List ℝ → List ℝ → ℝ
  | row :: ws, u :: us, v => u * linL row v + bilL ws us v
  | _, _, _ => 0

/-- `∑ j, v j * (r · r j)`. -/
def crossL (r : List SNat) : List (List SNat) → List ℝ → ℝ
  | r' :: rs, v :: vs => v * dotReal r r' + crossL r rs vs
  | _, _ => 0

/-- The quadratic form of `R Rᵀ`. -/
def gramL : List (List SNat) → List ℝ → ℝ
  | r :: rs, v :: vs => v ^ 2 * dotReal r r + 2 * v * crossL r rs vs + gramL rs vs
  | _, _ => 0

/-- `∑ i, o i * v i ^ 2`. -/
def offL : List Nat → List ℝ → ℝ
  | o :: os, v :: vs => (o : ℝ) * v ^ 2 + offL os vs
  | _, _ => 0

lemma linL_nil (xs : List SNat) : linL xs [] = 0 := by cases xs <;> rfl

lemma bilL_nil (W : List (List SNat)) (v : List ℝ) : bilL W [] v = 0 := by cases W <;> rfl

lemma offL_nil (o : List Nat) : offL o [] = 0 := by cases o <;> rfl

lemma two_mul_ge (e x v : ℝ) : 0 ≤ 2 * x * (e * v) + |e| * v ^ 2 + |e| * x ^ 2 := by
  rcases abs_cases e with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · nlinarith [mul_nonneg h' (sq_nonneg (x + v))]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h'.le) (sq_nonneg (x - v))]

lemma rowK_sound (S2 C : Nat) (r : List SNat) (rs : List (List SNat)) :
    ∀ (wt : List SNat) (ws : List (List SNat)) (off : List Nat) (acc : Nat)
      (K : List (List SNat) → List Nat → Nat → Bool), rowK S2 C r rs wt ws off acc K = true →
      ∃ T O a, K T O a = true ∧
        (∀ (x : ℝ) (v u : List ℝ), bilL ws v (x :: u) = x * linL wt v + bilL T v u) ∧
        ∀ (x : ℝ) (v : List ℝ), (acc : ℝ) * x ^ 2 + offL off v ≤
          (a : ℝ) * x ^ 2 + offL O v + 2 * x * (S2 * linL wt v - C * crossL r rs v) := by
  induction rs with
  | nil =>
    intro wt ws off acc K h
    cases wt with
    | cons _ _ => exact absurd h Bool.false_ne_true
    | nil =>
    cases ws with
    | cons _ _ => exact absurd h Bool.false_ne_true
    | nil =>
    cases off with
    | cons _ _ => exact absurd h Bool.false_ne_true
    | nil => exact ⟨[], [], acc, h, by simp [bilL, linL], by simp [offL, linL, crossL]⟩
  | cons r' rs ih =>
    intro wt ws off acc K h
    cases wt with
    | nil => exact absurd h Bool.false_ne_true
    | cons w wt =>
    cases ws with
    | nil => exact absurd h Bool.false_ne_true
    | cons row ws =>
    cases row with
    | nil => exact absurd h Bool.false_ne_true
    | cons b t =>
    cases off with
    | nil => exact absurd h Bool.false_ne_true
    | cons o off =>
    change Bool.rec (motive := fun _ => Bool) false
      (rowK S2 C r rs wt ws off (Nat.add acc (resK S2 C w r r'))
        (fun T O a => K (t :: T) (Nat.add o (resK S2 C w r r') :: O) a)) (SNat.beq w b) = true at h
    cases hb : SNat.beq w b with
    | false => rw [hb] at h; exact absurd h Bool.false_ne_true
    | true =>
    rw [hb] at h
    obtain ⟨T, O, a, hK, h1, h2⟩ := ih _ _ _ _ _ h
    obtain rfl := SNat.beq_sound hb
    refine ⟨t :: T, _ :: O, a, hK, fun x v u => ?_, fun x v => ?_⟩
    · cases v with
      | nil => simp [bilL, linL]
      | cons y v => simp only [bilL, linL, h1 x v u]; ring
    · have e0 := resK_cast S2 C w r r'
      cases v with
      | nil =>
        have h3 := h2 x []
        simp only [Nat.add_eq, Nat.cast_add, offL_nil, linL_nil, crossL] at h3 ⊢
        have h4 : (0 : ℝ) ≤ (resK S2 C w r r' : ℝ) * x ^ 2 := by positivity
        linarith
      | cons y v =>
        have h3 := h2 x v
        have h4 := two_mul_ge ((S2 : ℝ) * w.toReal - C * dotReal r r') x y
        rw [← e0] at h4
        simp only [offL, linL, crossL, Nat.add_eq, Nat.cast_add] at h3 ⊢
        linarith

lemma psdK_sound (S2 C : Nat) (rs : List (List SNat)) :
    ∀ (ws : List (List SNat)) (off : List Nat), psdK S2 C rs ws off = true →
      ∀ v : List ℝ, C * gramL rs v + offL off v ≤ S2 * bilL ws v v := by
  induction rs with
  | nil =>
    intro ws off h v
    cases ws with
    | cons _ _ => exact absurd h Bool.false_ne_true
    | nil =>
    cases off with
    | cons _ _ => exact absurd h Bool.false_ne_true
    | nil => simp [gramL, offL, bilL]
  | cons r rs ih =>
    intro ws off h v
    cases ws with
    | nil => exact absurd h Bool.false_ne_true
    | cons row ws =>
    cases row with
    | nil => exact absurd h Bool.false_ne_true
    | cons w wt =>
    cases off with
    | nil => exact absurd h Bool.false_ne_true
    | cons o off =>
    cases w with
    | m _ => exact absurd h Bool.false_ne_true
    | p a =>
    change rowK S2 C r rs wt ws off (Nat.add o (Nat.mul C (dotK r r 0 0).1)) (fun T O acc =>
      Bool.rec (motive := fun _ => Bool) false (psdK S2 C rs T O)
        (Nat.ble acc (Nat.add (Nat.mul S2 a) (Nat.mul C (dotK r r 0 0).2)))) = true at h
    obtain ⟨T, O, acc, hK, h1, h2⟩ := rowK_sound S2 C r rs _ _ _ _ _ h
    cases v with
    | nil => simp [gramL, offL_nil, bilL_nil]
    | cons x v =>
    cases hb : Nat.ble acc (Nat.add (Nat.mul S2 a) (Nat.mul C (dotK r r 0 0).2)) with
    | false => simp only [hb] at hK; exact absurd hK Bool.false_ne_true
    | true =>
    simp only [hb] at hK
    have h3 := ih T O hK v
    have h4 := h2 x v
    have h5 : (acc : ℝ) ≤ S2 * a + C * (dotK r r 0 0).2 := by
      have := Nat.cast_le (α := ℝ).mpr (Nat.ble_eq.mp hb)
      simpa using this
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg x)
    have h7 := dotK_spec r r
    simp only [gramL, offL, bilL, linL, h1 x v v, SNat.toReal, ← h7]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at h4
    linarith

/-- `∑ i, v i * (row i of R)`, as a function of the column. -/
def combL : List (List SNat) → List ℝ → Nat → ℝ
  | r :: rs, v :: vs, k => v * getSNatR r k + combL rs vs k
  | _, _, _ => 0

lemma crossL_eq (r : List SNat) {m : Nat} (hr : r.length ≤ m) (rs : List (List SNat)) :
    ∀ v : List ℝ, crossL r rs v = ∑ k : Fin m, getSNatR r k.val * combL rs v k.val := by
  induction rs with
  | nil => intro v; simp [crossL, combL]
  | cons r' rs ih =>
    intro v
    cases v with
    | nil => simp [crossL, combL]
    | cons x v =>
      simp only [crossL, combL, ih, dotReal_eq_sum_fin r r' m hr, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring

lemma gramL_eq {m : Nat} (rs : List (List SNat)) (hr : ∀ r ∈ rs, r.length ≤ m) :
    ∀ v : List ℝ, gramL rs v = ∑ k : Fin m, combL rs v k.val ^ 2 := by
  induction rs with
  | nil => intro v; simp [gramL, combL]
  | cons r rs ih =>
    intro v
    cases v with
    | nil => simp [gramL, combL]
    | cons x v =>
      have h0 := hr r List.mem_cons_self
      simp only [gramL, combL, ih fun r h => hr r (List.mem_cons_of_mem _ h), crossL_eq r h0,
        dotReal_eq_sum_fin r r m h0, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring

lemma exists_length_le (rs : List (List SNat)) : ∃ m, ∀ r ∈ rs, r.length ≤ m := by
  induction rs with
  | nil => exact ⟨0, by simp⟩
  | cons r rs ih =>
    obtain ⟨m, h⟩ := ih
    refine ⟨max r.length m, fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact le_max_left _ _
    · exact (h s hs).trans (le_max_right _ _)

lemma gramL_nonneg (rs : List (List SNat)) (v : List ℝ) : 0 ≤ gramL rs v := by
  obtain ⟨m, h⟩ := exists_length_le rs
  rw [gramL_eq rs h v]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma offL_nonneg : ∀ (o : List Nat) (v : List ℝ), 0 ≤ offL o v
  | [], _ => le_rfl
  | _ :: _, [] => le_rfl
  | o :: os, x :: v => add_nonneg (by positivity) (offL_nonneg os v)

lemma linL_ofFn : ∀ (n : Nat) (row : List SNat) (x : Fin n → ℝ),
    linL row (List.ofFn x) = ∑ j : Fin n, getSNatR row j.val * x j
  | 0, row, x => by simp [linL_nil]
  | n + 1, [], x => by simp [linL, getSNatR]
  | n + 1, w :: row, x => by
    rw [List.ofFn_succ, linL, linL_ofFn n row, Fin.sum_univ_succ]
    simp [getSNatR]

lemma bilL_ofFn (v : List ℝ) : ∀ (n : Nat) (W : List (List SNat)) (x : Fin n → ℝ),
    bilL W (List.ofFn x) v = ∑ i : Fin n, x i * linL (W.getD i.val []) v
  | 0, W, x => by simp [bilL_nil]
  | n + 1, [], x => by simp [bilL, linL]
  | n + 1, row :: W, x => by
    rw [List.ofFn_succ, bilL, bilL_ofFn v n W, Fin.sum_univ_succ]
    simp

lemma matEntry_eq_getD (W : List (List SNat)) (i j : Nat) :
    matEntry W i j = getSNatR (W.getD i []) j := by
  rw [matEntry, List.getD_eq_getElem?_getD]
  cases W[i]? <;> simp [getSNatR]

/-- A matrix passing `psdOK` has nonnegative quadratic form. -/
theorem psdOK_sound {S2 C : Nat} {W R : List (List SNat)} (h : psdOK S2 C W R = true) {n : Nat}
    (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, matEntry W i.val j.val * x i * x j := by
  unfold psdOK at h
  cases hb : Nat.blt 0 S2 with
  | false => rw [hb] at h; exact absurd h Bool.false_ne_true
  | true =>
  rw [hb] at h
  have hS : (0 : ℝ) < S2 := Nat.cast_pos.mpr (Nat.blt_eq.mp hb)
  have h1 := psdK_sound S2 C R W (zerosK R) h (List.ofFn x)
  have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (gramL_nonneg R (List.ofFn x))
  have h3 := offL_nonneg (zerosK R) (List.ofFn x)
  have h4 : 0 ≤ bilL W (List.ofFn x) (List.ofFn x) := by
    by_contra hc
    nlinarith [mul_pos hS (neg_pos.mpr (not_le.mp hc))]
  rw [bilL_ofFn] at h4
  convert h4 using 2 with i
  rw [linL_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matEntry_eq_getD]
  ring

end CongruentCylinders
