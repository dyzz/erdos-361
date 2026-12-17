module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section


/-!
# ScalarR4 · Aff: rational affine forms in `(a, τ, y)` and Farkas certificates

A certificate domain is a list of affine forms `g` with `g ≥ 0`.  A guard `f ≥ 0` on the
domain is certified by nonnegative multipliers `λₖ` with
`f - Σ λₖ gₖ = μ` constant, `μ ≥ 0` (`farkasOK`, sound by `farkasOK_sound`).
Everything is computable over `ℚ` and evaluated in `ℝ`.
-/

set_option autoImplicit false

namespace Leanify.ScalarR4

/-- `c0 + ca·a + ct·τ + cy·y`. -/
structure Aff where
  c0 : ℚ
  ca : ℚ
  ct : ℚ
  cy : ℚ := 0
  deriving DecidableEq, Repr

namespace Aff

def const (q : ℚ) : Aff := ⟨q, 0, 0, 0⟩
def A : Aff := ⟨0, 1, 0, 0⟩
def T : Aff := ⟨0, 0, 1, 0⟩
def Y : Aff := ⟨0, 0, 0, 1⟩
def zero : Aff := ⟨0, 0, 0, 0⟩

instance : Add Aff := ⟨fun f g => ⟨f.c0 + g.c0, f.ca + g.ca, f.ct + g.ct, f.cy + g.cy⟩⟩
instance : Sub Aff := ⟨fun f g => ⟨f.c0 - g.c0, f.ca - g.ca, f.ct - g.ct, f.cy - g.cy⟩⟩
instance : SMul ℚ Aff := ⟨fun q f => ⟨q * f.c0, q * f.ca, q * f.ct, q * f.cy⟩⟩

@[simp] theorem add_c0 (f g : Aff) : (f + g).c0 = f.c0 + g.c0 := rfl
@[simp] theorem add_ca (f g : Aff) : (f + g).ca = f.ca + g.ca := rfl
@[simp] theorem add_ct (f g : Aff) : (f + g).ct = f.ct + g.ct := rfl
@[simp] theorem add_cy (f g : Aff) : (f + g).cy = f.cy + g.cy := rfl
@[simp] theorem sub_c0 (f g : Aff) : (f - g).c0 = f.c0 - g.c0 := rfl
@[simp] theorem sub_ca (f g : Aff) : (f - g).ca = f.ca - g.ca := rfl
@[simp] theorem sub_ct (f g : Aff) : (f - g).ct = f.ct - g.ct := rfl
@[simp] theorem sub_cy (f g : Aff) : (f - g).cy = f.cy - g.cy := rfl
@[simp] theorem smul_c0 (q : ℚ) (f : Aff) : (q • f).c0 = q * f.c0 := rfl
@[simp] theorem smul_ca (q : ℚ) (f : Aff) : (q • f).ca = q * f.ca := rfl
@[simp] theorem smul_ct (q : ℚ) (f : Aff) : (q • f).ct = q * f.ct := rfl
@[simp] theorem smul_cy (q : ℚ) (f : Aff) : (q • f).cy = q * f.cy := rfl

/-- Real evaluation. -/
def ev (f : Aff) (a t y : ℝ) : ℝ := f.c0 + f.ca * a + f.ct * t + f.cy * y

@[simp] theorem ev_add (f g : Aff) (a t y : ℝ) : (f + g).ev a t y = f.ev a t y + g.ev a t y := by
  simp [ev]; ring
@[simp] theorem ev_sub (f g : Aff) (a t y : ℝ) : (f - g).ev a t y = f.ev a t y - g.ev a t y := by
  simp [ev]; ring
@[simp] theorem ev_smul (q : ℚ) (f : Aff) (a t y : ℝ) : (q • f).ev a t y = q * f.ev a t y := by
  simp [ev]; ring
@[simp] theorem ev_const (q : ℚ) (a t y : ℝ) : (const q).ev a t y = q := by simp [ev, const]
@[simp] theorem ev_A (a t y : ℝ) : A.ev a t y = a := by simp [ev, A]
@[simp] theorem ev_T (a t y : ℝ) : T.ev a t y = t := by simp [ev, T]
@[simp] theorem ev_Y (a t y : ℝ) : Y.ev a t y = y := by simp [ev, Y]
@[simp] theorem ev_zero (a t y : ℝ) : zero.ev a t y = 0 := by simp [ev, zero]

/-- Is the form a constant? -/
def isConst (f : Aff) : Bool := f.ca == 0 && f.ct == 0 && f.cy == 0

theorem ev_of_isConst {f : Aff} (h : f.isConst = true) (a t y : ℝ) : f.ev a t y = f.c0 := by
  simp only [isConst, Bool.and_eq_true, beq_iff_eq] at h
  simp [ev, h.1.1, h.1.2, h.2]

end Aff

/-- A domain: all forms nonnegative. -/
def domHolds (D : List Aff) (a t y : ℝ) : Prop := ∀ g ∈ D, 0 ≤ g.ev a t y

/-- Farkas multipliers. -/
abbrev Dual := List (ℕ × ℚ)

/-- `Σ λₖ gₖ`. -/
def dualSum (D : List Aff) : Dual → Aff
  | [] => Aff.zero
  | (k, l) :: rest => l • (D.getD k Aff.zero) + dualSum D rest

/-- Certificate check for `f ≥ 0` on `D`. -/
def farkasOK (D : List Aff) (f : Aff) (ls : Dual) : Bool :=
  ls.all (fun p => decide (0 ≤ p.2) && decide (p.1 < D.length)) &&
    (let r := f - dualSum D ls; r.isConst && decide (0 ≤ r.c0))

theorem dualSum_nonneg {D : List Aff} {a t y : ℝ} (hD : domHolds D a t y) :
    ∀ ls : Dual, ls.all (fun p => decide (0 ≤ p.2) && decide (p.1 < D.length)) = true →
      0 ≤ (dualSum D ls).ev a t y := by
  intro ls
  induction ls with
  | nil => intro _; simp [dualSum]
  | cons p rest ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hk⟩, hr⟩ := h
    simp only [dualSum, Aff.ev_add, Aff.ev_smul]
    have hg : 0 ≤ (D.getD p.1 Aff.zero).ev a t y := by
      rw [List.getD_eq_getElem _ _ hk]
      exact hD _ (List.getElem_mem hk)
    have : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hl
    exact add_nonneg (mul_nonneg this hg) (ih hr)

theorem farkasOK_sound {D : List Aff} {f : Aff} {ls : Dual} (h : farkasOK D f ls = true)
    {a t y : ℝ} (hD : domHolds D a t y) : 0 ≤ f.ev a t y := by
  simp only [farkasOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hc, h0⟩ := h
  have h1 := dualSum_nonneg hD ls hl
  have h2 := Aff.ev_of_isConst hc a t y
  have h3 : (0 : ℝ) ≤ ((f - dualSum D ls).c0 : ℝ) := by exact_mod_cast h0
  rw [Aff.ev_sub] at h2
  linarith

/-- `f ≤ g` on the domain. -/
def leOK (D : List Aff) (f g : Aff) (ls : Dual) : Bool := farkasOK D (g - f) ls

theorem leOK_sound {D : List Aff} {f g : Aff} {ls : Dual} (h : leOK D f g ls = true)
    {a t y : ℝ} (hD : domHolds D a t y) : f.ev a t y ≤ g.ev a t y := by
  have := farkasOK_sound h hD
  rw [Aff.ev_sub] at this; linarith

end Leanify.ScalarR4
