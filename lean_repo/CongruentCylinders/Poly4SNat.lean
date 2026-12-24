/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CongruentCylinders.CholeskyNat
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact four-variable polynomial arithmetic over `SNat`

Polynomials in four variables are nested coefficient lists (`P4`, Horner form) or sparse term lists
(`SP`). All operations use only `Nat` arithmetic, so the kernel can evaluate them. Evaluation is
defined in an arbitrary commutative `ℝ`-algebra: it is used in `ℝ` for the inequalities and in
`MvPolynomial (Fin 3) ℝ` for the symbolic Fourier transform.
-/

@[expose] public section

namespace CongruentCylinders

open scoped BigOperators

/-- Pure GMP-`Nat` negation of `SNat`. -/
@[inline] def sNatNeg : SNat → SNat
  | .p n => .m n
  | .m n => .p n

lemma sNatNeg_toReal (a : SNat) : (sNatNeg a).toReal = -a.toReal := by
  cases a <;> simp [sNatNeg, SNat.toReal]

/-- Pure GMP-`Nat` addition of `SNat`. -/
@[inline] def sNatAdd : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.add a b)
  | .m a, .m b => .m (Nat.add a b)
  | .p a, .m b => if Nat.ble b a then .p (Nat.sub a b) else .m (Nat.sub b a)
  | .m a, .p b => if Nat.ble a b then .p (Nat.sub b a) else .m (Nat.sub a b)

lemma sNatAdd_toReal (a b : SNat) : (sNatAdd a b).toReal = a.toReal + b.toReal := by
  cases a with
  | p x =>
    cases b with
    | p y => simp [sNatAdd, SNat.toReal]
    | m y =>
      simp only [sNatAdd]
      cases h : Nat.ble y x
      · have hlt : x < y := by
          by_contra hle; push Not at hle
          have ht : Nat.ble y x = true := Nat.ble_eq.mpr hle
          rw [ht] at h; exact Bool.noConfusion h
        simp only [Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub (le_of_lt hlt)]; ring
      · have hle : y ≤ x := Nat.ble_eq.mp h
        simp only [↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hle]; ring
  | m x =>
    cases b with
    | p y =>
      simp only [sNatAdd]
      cases h : Nat.ble x y
      · have hlt : y < x := by
          by_contra hle; push Not at hle
          have ht : Nat.ble x y = true := Nat.ble_eq.mpr hle
          rw [ht] at h; exact Bool.noConfusion h
        simp only [Bool.false_eq_true, ↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub (le_of_lt hlt)]; ring
      · have hle : x ≤ y := Nat.ble_eq.mp h
        simp only [↓reduceIte, SNat.toReal, Nat.sub_eq, Nat.cast_sub hle]; ring
    | m y => simp [sNatAdd, SNat.toReal]; ring

/-- Pure GMP-`Nat` multiplication of `SNat`. -/
@[inline] def sNatMul : SNat → SNat → SNat
  | .p a, .p b => .p (Nat.mul a b)
  | .m a, .m b => .p (Nat.mul a b)
  | .p a, .m b => .m (Nat.mul a b)
  | .m a, .p b => .m (Nat.mul a b)

lemma sNatMul_toReal (a b : SNat) : (sNatMul a b).toReal = a.toReal * b.toReal := by
  cases a <;> cases b <;> simp [sNatMul, SNat.toReal]

/-- Pure GMP-`Nat` zero test for `SNat`. -/
@[inline] def sNatIsZero : SNat → Bool
  | .p n => Nat.beq n 0
  | .m n => Nat.beq n 0

lemma sNatIsZero_sound (a : SNat) (h : sNatIsZero a = true) : a.toReal = 0 := by
  cases a with
  | p n => simp [sNatIsZero, Nat.beq_eq] at h; simp [SNat.toReal, h]
  | m n => simp [sNatIsZero, Nat.beq_eq] at h; simp [SNat.toReal, h]

/-- Pure GMP-`Nat` equality test for `SNat` (treating `.p 0` and `.m 0` as equal). -/
@[inline] def sNatEqVal (a b : SNat) : Bool :=
  sNatIsZero (sNatAdd a (sNatNeg b))

lemma sNatEqVal_sound (a b : SNat) (h : sNatEqVal a b = true) : a.toReal = b.toReal := by
  have h0 := sNatIsZero_sound _ h
  rw [sNatAdd_toReal, sNatNeg_toReal] at h0
  linarith

/-! ## One level of nested lists -/

section Level

variable {α : Type}

/-- Apply `f` at position `n`, padding with `emp`. -/
def insAt (emp : α) (f : α → α) : Nat → List α → List α
  | 0, [] => [f emp]
  | 0, r :: rs => f r :: rs
  | n + 1, [] => emp :: insAt emp f n []
  | n + 1, r :: rs => r :: insAt emp f n rs

/-- Coefficientwise addition. -/
def addL (add : α → α → α) : List α → List α → List α
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => add a b :: addL add as bs

/-- Prepend `n` copies of `emp` (multiplication by the `n`-th power of the variable). -/
def padL (emp : α) : Nat → List α → List α
  | 0, L => L
  | n + 1, L => emp :: padL emp n L

/-- `padL`, except that the zero polynomial stays empty. -/
def shiftL (emp : α) (n : Nat) (L : List α) : List α :=
  match L with
  | [] => []
  | r :: rs => padL emp n (r :: rs)

/-- Test that every coefficient vanishes. -/
def zeroL (z : α → Bool) : List α → Bool
  | [] => true
  | r :: rs => if z r then zeroL z rs else false

/-- Test equality of two coefficient lists up to trailing zeros. -/
def eqL (z : α → Bool) (e : α → α → Bool) : List α → List α → Bool
  | [], bs => zeroL z bs
  | a :: as, [] => zeroL z (a :: as)
  | a :: as, b :: bs => if e a b then eqL z e as bs else false

variable {A : Type*} [CommRing A]

/-- Horner evaluation. -/
def evL (ev : α → A) (x : A) : List α → A
  | [] => 0
  | r :: rs => ev r + x * evL ev x rs

lemma evL_insAt {ev : α → A} {emp : α} {f : α → α} {δ : A} (hemp : ev emp = 0)
    (hf : ∀ r, ev (f r) = ev r + δ) (x : A) (n : Nat) (L : List α) :
    evL ev x (insAt emp f n L) = evL ev x L + x ^ n * δ := by
  induction n generalizing L with
  | zero => cases L <;> simp [insAt, evL, hf, hemp]; ring
  | succ n ih => cases L <;> simp [insAt, evL, ih, hemp] <;> ring

lemma evL_addL {ev : α → A} {add : α → α → α} (h : ∀ r s, ev (add r s) = ev r + ev s) (x : A)
    (L M : List α) : evL ev x (addL add L M) = evL ev x L + evL ev x M := by
  induction L generalizing M with
  | nil => simp [addL, evL]
  | cons r rs ih => cases M <;> simp [addL, evL, h, ih]; ring

lemma evL_map {ev : α → A} {f : α → α} {κ : A} (h : ∀ r, ev (f r) = κ * ev r) (x : A)
    (L : List α) : evL ev x (L.map f) = κ * evL ev x L := by
  induction L with
  | nil => simp [evL]
  | cons r rs ih => simp only [List.map_cons, evL, h, ih]; ring

lemma evL_shiftL {ev : α → A} {emp : α} (hemp : ev emp = 0) (x : A) (n : Nat) (L : List α) :
    evL ev x (shiftL emp n L) = x ^ n * evL ev x L := by
  have hp : ∀ M : List α, evL ev x (padL emp n M) = x ^ n * evL ev x M := by
    intro M
    induction n with
    | zero => simp [padL]
    | succ n ih => simp only [padL, evL, ih, hemp]; ring
  cases L with
  | nil => simp [shiftL, evL]
  | cons r rs => exact hp _

lemma evL_shiftL_nil (ev : α → A) (y x : A) (n : Nat) (L : List (List α)) :
    evL (evL ev y) x (shiftL [] n L) = x ^ n * evL (evL ev y) x L :=
  evL_shiftL (ev := evL ev y) (emp := []) rfl x n L

lemma evL_zeroL {ev : α → A} {z : α → Bool} (h : ∀ r, z r = true → ev r = 0) (x : A)
    (L : List α) (hL : zeroL z L = true) : evL ev x L = 0 := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    simp only [zeroL, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at hL
    simp [evL, h r hL.1, ih hL.2]

lemma evL_eqL {ev : α → A} {z : α → Bool} {e : α → α → Bool} (hz : ∀ r, z r = true → ev r = 0)
    (he : ∀ r s, e r s = true → ev r = ev s) (x : A) (L M : List α) (h : eqL z e L M = true) :
    evL ev x L = evL ev x M := by
  induction L generalizing M with
  | nil => rw [evL_zeroL hz x M h, evL]
  | cons r rs ih =>
    cases M with
    | nil => rw [evL_zeroL hz x (r :: rs) h, evL]
    | cons s ss =>
      simp only [eqL, Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [evL, he r s h.1, ih ss h.2]

end Level

/-! ## Four-variable polynomials -/

/-- Dense polynomials in 1, 2, 3, 4 variables, in Horner form (outermost variable first). -/
abbrev P1 := List SNat
abbrev P2 := List P1
abbrev P3 := List P2
abbrev P4 := List P3

/-- A term `(c, i, j, k, l)` stands for `c · a^i b^j c^k d^l`. -/
abbrev Term := SNat × Nat × Nat × Nat × Nat

/-- Sparse polynomials. -/
abbrev SP := List Term

def p4Add : P4 → P4 → P4 := addL (addL (addL (addL sNatAdd)))

/-- Add a single term to a dense polynomial. -/
def p4Ins (t : Term) (P : P4) : P4 :=
  insAt [] (insAt [] (insAt [] (insAt (.p 0) (sNatAdd t.1) t.2.2.2.2) t.2.2.2.1) t.2.2.1) t.2.1 P

/-- Add all terms of a sparse polynomial to a dense polynomial. -/
def insSP : SP → P4 → P4
  | [], P => P
  | t :: ts, P => p4Ins t (insSP ts P)

/-- Multiply a dense polynomial by a term. -/
def mulTerm (t : Term) (P : P4) : P4 :=
  shiftL [] t.2.1 (P.map fun q => shiftL [] t.2.2.1 (q.map fun r =>
    shiftL [] t.2.2.2.1 (r.map fun s => shiftL (.p 0) t.2.2.2.2 (s.map (sNatMul t.1)))))

/-- Multiply a dense polynomial by a sparse one. -/
def mulSP : SP → P4 → P4
  | [], _ => []
  | t :: ts, P => p4Add (mulTerm t P) (mulSP ts P)

def p4Eq : P4 → P4 → Bool :=
  eqL (zeroL (zeroL (zeroL sNatIsZero))) (eqL (zeroL (zeroL sNatIsZero))
    (eqL (zeroL sNatIsZero) (eqL sNatIsZero sNatEqVal)))

/-- Flatten one level, tracking the index. -/
def flatL {α : Type} (f : Nat → α → SP) : Nat → List α → SP
  | _, [] => []
  | n, r :: rs => f n r ++ flatL f (n + 1) rs

/-- List of nonzero terms. -/
def toSP (P : P4) : SP :=
  flatL (fun i q => flatL (fun j r => flatL (fun k s => flatL (fun l c =>
    if sNatIsZero c then [] else [(c, i, j, k, l)]) 0 s) 0 r) 0 q) 0 P

/-- Apply `f` to all terms. -/
def mapSP (f : Term → Term) : SP → SP
  | [] => []
  | t :: ts => f t :: mapSP f ts

/-- Replace each term by a sparse polynomial. -/
def bindSP (f : Term → SP) : SP → SP
  | [] => []
  | t :: ts => f t ++ bindSP f ts

section Eval

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A coefficient, as an element of the `ℝ`-algebra `A`. -/
def cEv (x : SNat) : A := algebraMap ℝ A x.toReal

def tEv (a b c d : A) (t : Term) : A :=
  cEv t.1 * (a ^ t.2.1 * b ^ t.2.2.1 * c ^ t.2.2.2.1 * d ^ t.2.2.2.2)

def spEv (a b c d : A) : SP → A
  | [] => 0
  | t :: ts => tEv a b c d t + spEv a b c d ts

def p4Ev (a b c d : A) : P4 → A := evL (evL (evL (evL cEv d) c) b) a

lemma cEv_zero : (cEv (.p 0) : A) = 0 := by simp [cEv, SNat.toReal]

lemma cEv_add (x y : SNat) : (cEv (sNatAdd x y) : A) = cEv x + cEv y := by
  simp [cEv, sNatAdd_toReal]

lemma cEv_mul (x y : SNat) : (cEv (sNatMul x y) : A) = cEv x * cEv y := by
  simp [cEv, sNatMul_toReal]

lemma cEv_isZero (x : SNat) (h : sNatIsZero x = true) : (cEv x : A) = 0 := by
  simp [cEv, sNatIsZero_sound x h]

lemma cEv_eqVal (x y : SNat) (h : sNatEqVal x y = true) : (cEv x : A) = cEv y := by
  simp [cEv, sNatEqVal_sound x y h]

variable (a b c d : A)

lemma spEv_append (S T : SP) : spEv a b c d (S ++ T) = spEv a b c d S + spEv a b c d T := by
  induction S with
  | nil => simp [spEv]
  | cons t ts ih => simp only [List.cons_append, spEv, ih]; ring

lemma p4Ev_add (P Q : P4) : p4Ev a b c d (p4Add P Q) = p4Ev a b c d P + p4Ev a b c d Q :=
  evL_addL (evL_addL (evL_addL (evL_addL cEv_add d) c) b) a P Q

lemma p4Ev_ins (t : Term) (P : P4) :
    p4Ev a b c d (p4Ins t P) = tEv a b c d t + p4Ev a b c d P := by
  have h := evL_insAt (ev := evL (evL (evL (cEv (A := A)) d) c) b) (emp := []) rfl
    (evL_insAt (emp := []) rfl
      (evL_insAt (emp := []) rfl
        (evL_insAt cEv_zero (fun r => (cEv_add t.1 r).trans (add_comm _ _)) d t.2.2.2.2)
        c t.2.2.2.1) b t.2.2.1) a t.2.1 P
  rw [p4Ev, p4Ins, h, tEv]
  ring

lemma p4Ev_insSP (S : SP) (P : P4) :
    p4Ev a b c d (insSP S P) = spEv a b c d S + p4Ev a b c d P := by
  induction S with
  | nil => simp [insSP, spEv]
  | cons t ts ih => rw [insSP, p4Ev_ins, ih, spEv]; ring

lemma p4Ev_nil : p4Ev a b c d [] = 0 := rfl

lemma p4Ev_mulTerm (t : Term) (P : P4) :
    p4Ev a b c d (mulTerm t P) = tEv a b c d t * p4Ev a b c d P := by
  have h1 : ∀ s : P1, evL cEv d (shiftL (.p 0) t.2.2.2.2 (s.map (sNatMul t.1))) =
      (d ^ t.2.2.2.2 * cEv t.1) * evL cEv d s := fun s => by
    rw [evL_shiftL cEv_zero, evL_map (cEv_mul t.1)]; ring
  have h2 : ∀ r : P2, evL (evL cEv d) c (shiftL [] t.2.2.2.1 (r.map fun s =>
      shiftL (.p 0) t.2.2.2.2 (s.map (sNatMul t.1)))) =
      (c ^ t.2.2.2.1 * (d ^ t.2.2.2.2 * cEv t.1)) * evL (evL cEv d) c r := fun r => by
    rw [evL_shiftL_nil, evL_map h1]; ring
  have h3 : ∀ q : P3, evL (evL (evL cEv d) c) b (shiftL [] t.2.2.1 (q.map fun r =>
      shiftL [] t.2.2.2.1 (r.map fun s => shiftL (.p 0) t.2.2.2.2 (s.map (sNatMul t.1))))) =
      (b ^ t.2.2.1 * (c ^ t.2.2.2.1 * (d ^ t.2.2.2.2 * cEv t.1))) *
        evL (evL (evL cEv d) c) b q := fun q => by
    rw [evL_shiftL_nil, evL_map h2]; ring
  rw [p4Ev, mulTerm, evL_shiftL_nil, evL_map h3, tEv]
  ring

lemma p4Ev_mulSP (S : SP) (P : P4) :
    p4Ev a b c d (mulSP S P) = spEv a b c d S * p4Ev a b c d P := by
  induction S with
  | nil => simp [mulSP, spEv, p4Ev_nil]
  | cons t ts ih => rw [mulSP, p4Ev_add, p4Ev_mulTerm, ih, spEv]; ring

lemma p4Ev_eq (P Q : P4) (h : p4Eq P Q = true) : p4Ev a b c d P = p4Ev a b c d Q := by
  have z1 := fun s => evL_zeroL (ev := cEv (A := A)) cEv_isZero d s
  have z2 := fun s => evL_zeroL z1 c s
  have z3 := fun s => evL_zeroL z2 b s
  exact evL_eqL z3 (evL_eqL z2 (evL_eqL z1 (evL_eqL cEv_isZero cEv_eqVal d) c) b) a P Q h

lemma spEv_flatL {α : Type} {f : Nat → α → SP} {ev : α → A} {x g : A}
    (h : ∀ n r, spEv a b c d (f n r) = g * x ^ n * ev r) (n : Nat) (L : List α) :
    spEv a b c d (flatL f n L) = g * x ^ n * evL ev x L := by
  induction L generalizing n with
  | nil => simp [flatL, evL, spEv]
  | cons r rs ih => simp only [flatL, evL, spEv_append, h, ih]; ring

lemma spEv_toSP (P : P4) : spEv a b c d (toSP P) = p4Ev a b c d P := by
  have h1 : ∀ i j k (l : Nat) (x : SNat),
      spEv a b c d (if sNatIsZero x then [] else [(x, i, j, k, l)]) =
        (a ^ i * b ^ j * c ^ k) * d ^ l * cEv x := by
    intro i j k l x
    cases hx : sNatIsZero x
    · simp [spEv, tEv]; ring
    · simp [spEv, cEv_isZero x hx]
  have h := spEv_flatL a b c d (ev := evL (evL (evL cEv d) c) b) (g := 1) (x := a) (fun i q =>
    (spEv_flatL a b c d (ev := evL (evL cEv d) c) (g := a ^ i) (x := b) (fun j r =>
      (spEv_flatL a b c d (ev := evL cEv d) (g := a ^ i * b ^ j) (x := c) (fun k s =>
        (spEv_flatL a b c d (h1 i j k) 0 s).trans (by rw [pow_zero, mul_one])) 0 r).trans
          (by rw [pow_zero, mul_one])) 0 q).trans (by rw [pow_zero, mul_one, one_mul])) 0 P
  rw [toSP, h, p4Ev]
  ring

lemma spEv_mapSP {f : Term → Term} {a' b' c' d' : A}
    (h : ∀ t, tEv a b c d (f t) = tEv a' b' c' d' t) (S : SP) :
    spEv a b c d (mapSP f S) = spEv a' b' c' d' S := by
  induction S with
  | nil => rfl
  | cons t ts ih => simp only [mapSP, spEv, h, ih]

/-- `P + P ∘ ι`, where the substitution `ι` acts on terms through `f`. -/
def symStep (f : Term → Term) (P : P4) : P4 := p4Add P (insSP (mapSP f (toSP P)) [])

lemma p4Ev_symStep {f : Term → Term} {a' b' c' d' : A}
    (h : ∀ t, tEv a b c d (f t) = tEv a' b' c' d' t) (P : P4) :
    p4Ev a b c d (symStep f P) = p4Ev a b c d P + p4Ev a' b' c' d' P := by
  rw [symStep, p4Ev_add, p4Ev_insSP, spEv_mapSP a b c d h, spEv_toSP, p4Ev_nil, add_zero]

/-- Substitute `1 + a` for the outermost variable `a`. -/
def substSucc : P4 → P4
  | [] => []
  | r :: rs => p4Add [r] (p4Add (substSucc rs) (shiftL [] 1 (substSucc rs)))

lemma p4Ev_substSucc (P : P4) : p4Ev a b c d (substSucc P) = p4Ev (1 + a) b c d P := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    have h1 : p4Ev a b c d (shiftL [] 1 (substSucc rs)) = a ^ 1 * p4Ev a b c d (substSucc rs) :=
      evL_shiftL_nil _ b a 1 _
    rw [substSucc, p4Ev_add, p4Ev_add, h1, ih]
    simp only [p4Ev, evL]
    ring

lemma p4Ev_algHom {B : Type*} [CommRing B] [Algebra ℝ B] (f : A →ₐ[ℝ] B) (P : P4) :
    f (p4Ev a b c d P) = p4Ev (f a) (f b) (f c) (f d) P := by
  have key : ∀ {α : Type} {ev : α → A} {ev' : α → B}, (∀ r, f (ev r) = ev' r) → ∀ (x : A)
      (L : List α), f (evL ev x L) = evL ev' (f x) L := by
    intro α ev ev' h x L
    induction L with
    | nil => simp [evL]
    | cons r rs ih => simp [evL, h, ih]
  exact key (key (key (key (fun r => f.commutes _) d) c) b) a P

end Eval

/-! ## Weighted quadratic forms -/

/-- `∑ j, row[j] · B[j]`. -/
def linComb : List SNat → List SP → P4
  | r :: rs, b :: bs => insSP (mapSP (fun t => (sNatMul r t.1, t.2)) b) (linComb rs bs)
  | _, _ => []

/-- `∑ i, BL[i] · ∑ j, W[i][j] · BR[j]`. -/
def quadForm (BR : List SP) : List (List SNat) → List SP → P4
  | w :: ws, b :: bs => p4Add (mulSP b (linComb w BR)) (quadForm BR ws bs)
  | _, _ => []

/-- Real value of the `i`-th basis polynomial. -/
noncomputable def bVal (B : List SP) (a b c d : ℝ) (i : Nat) : ℝ := spEv a b c d (B.getD i [])

lemma cEv_real (x : SNat) : (cEv x : ℝ) = x.toReal := rfl

lemma p4Ev_linComb (row : List SNat) (B : List SP) (n : Nat) (hn : B.length = n) (a b c d : ℝ) :
    p4Ev a b c d (linComb row B) = ∑ j : Fin n, getSNatR row j.val * bVal B a b c d j.val := by
  induction B generalizing row n with
  | nil => subst hn; cases row <;> simp [linComb, p4Ev_nil]
  | cons s ss ih =>
    subst hn
    cases row with
    | nil => simp [linComb, p4Ev_nil, getSNatR]
    | cons r rs =>
      have h1 : ∀ S : SP, spEv a b c d (mapSP (fun t => (sNatMul r t.1, t.2)) S) =
          r.toReal * spEv a b c d S := by
        intro S
        induction S with
        | nil => simp [mapSP, spEv]
        | cons t ts iht => simp only [mapSP, spEv, tEv, cEv_mul, iht, cEv_real]; ring
      rw [linComb, p4Ev_insSP, h1, ih rs ss.length rfl, List.length_cons, Fin.sum_univ_succ]
      simp [getSNatR, bVal]

lemma p4Ev_quadForm (BR : List SP) (n : Nat) (hn : BR.length = n) (a b c d : ℝ)
    (W : List (List SNat)) (BL : List SP) (m : Nat) (hm : BL.length = m) :
    p4Ev a b c d (quadForm BR W BL) = ∑ i : Fin m, ∑ j : Fin n,
      matEntry W i.val j.val * bVal BL a b c d i.val * bVal BR a b c d j.val := by
  induction BL generalizing W m with
  | nil => subst hm; cases W <;> simp [quadForm, p4Ev_nil]
  | cons s ss ih =>
    subst hm
    cases W with
    | nil => simp [quadForm, p4Ev_nil, matEntry]
    | cons w ws =>
      rw [quadForm, p4Ev_add, p4Ev_mulSP, p4Ev_linComb w BR n hn, ih ws ss.length rfl,
        List.length_cons, Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [matEntry, bVal, Fin.val_zero, List.getElem?_cons_zero, List.getD_cons_zero]
        ring

end CongruentCylinders
