module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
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

@[expose] public section

-- Shortcut.W8T.FarkasZ
section
/-! # W8T: integer Farkas kernel (fast kernel evaluation)

Integer version of `Farkas.lean`: rows `f_i · y ≤ b_i` with integer data, a certificate is a positive scale `S`
and natural weights `W_i`; it proves `goal · y + c ≤ 0` from
`S·goal - ∑ W_i f_i ≤ 0` coefficientwise and `S·c + ∑ W_i b_i ≤ 0` (all `y ≥ 0`), or, with a box `0 ≤ y ≤ u`,
from `S·c + ∑ W_i b_i + u·∑_j max(0, (S·goal - ∑ W_i f_i)_j) ≤ 0`.  (A rational certificate `w_i = u_i/v_i` becomes
`S = lcm v_i`, `W_i = S·w_i`.) -/

set_option autoImplicit false

namespace Shortcut.W8T.Z

/-- sparse integer linear form -/
abbrev Form := List (ℕ × ℤ)

namespace Form
/-- real value of a sparse form at `y` -/
noncomputable def ev (f : Form) (y : ℕ → ℝ) : ℝ := (f.map fun p => (p.2 : ℝ) * y p.1).sum
/-- scalar multiple -/
def scale (w : ℤ) (f : Form) : Form := f.map fun p => (p.1, w * p.2)

theorem ev_cons (p : ℕ × ℤ) (f : Form) (y : ℕ → ℝ) : ev (p :: f) y = (p.2 : ℝ) * y p.1 + ev f y := by
  simp [ev]
theorem ev_append (f g : Form) (y : ℕ → ℝ) : ev (f ++ g) y = ev f y + ev g y := by
  simp [ev]
theorem ev_scale (w : ℤ) (f : Form) (y : ℕ → ℝ) : ev (scale w f) y = (w : ℝ) * ev f y := by
  induction f with
  | nil => simp [ev, scale]
  | cons p f ih =>
    have : scale w (p :: f) = (p.1, w * p.2) :: scale w f := rfl
    rw [this, ev_cons, ev_cons, ih]; push_cast; ring


end Form

/-- an inequality `f · y ≤ b` -/
structure Ineq where
  f : Form
  b : ℤ

/-- the inequality holds at `y` -/
def Ineq.Holds (r : Ineq) (y : ℕ → ℝ) : Prop := r.f.ev y ≤ (r.b : ℝ)





/-- certificate: scale and weights -/
structure Cert where
  S : ℕ
  terms : List (ℕ × ℕ)







end Shortcut.W8T.Z
end

-- Shortcut.W8T.Kernel
section
/-! # W8T: merge-based integer Farkas kernel (descriptor rows)

Rows are produced from certificate *descriptors* by a guarded function `rowOf : D → Option Ineq`
(`none` = the descriptor is not a row of the system).  The residual `S·goal - ∑ W_i f_i` is accumulated by
merging sparse forms (sorted inputs give a sorted, combined output; soundness does not need sortedness).
The check is entrywise: every residual entry `≤ 0` (variables `≥ 0`), or with a box `0 ≤ y ≤ u`,
`S·c + ∑ W_i b_i + u·∑ max(0, entry) ≤ 0`. -/

set_option autoImplicit false

namespace Shortcut.W8T.Z

/-- A zero balance needs no further box allowance. Eliminate it immediately. -/
def credit (a : ℕ × ℤ) : Form → Form
  | [] => [a]
  | b :: bs =>
    if a.1 < b.1 then a :: b :: bs
    else if b.1 < a.1 then b :: credit a bs
    else if a.2 + b.2 = 0 then bs else (a.1, a.2 + b.2) :: bs

theorem ev_credit (a : ℕ × ℤ) (f : Form) (y : ℕ → ℝ) :
    (credit a f).ev y = f.ev y + a.2 * y a.1 := by
  induction f with
  | nil => simp [credit, Form.ev]
  | cons b bs ih =>
    rw [credit]
    split
    · simp only [Form.ev_cons]; ring
    split
    · rw [Form.ev_cons, ih, Form.ev_cons]; ring
    rename_i h k
    have he : a.1 = b.1 := by omega
    split
    · rename_i hz
      have hz' : (a.2 : ℝ) + b.2 = 0 := by exact_mod_cast hz
      rw [Form.ev_cons, he, show (a.2 : ℝ) = -b.2 by linarith only [hz']]; ring
    · simp only [Form.ev_cons, he]; push_cast; ring

def merge (f g : Form) : Form := g.foldl (fun t x => credit x t) f

theorem ev_merge (f g : Form) (y : ℕ → ℝ) : (merge f g).ev y = f.ev y + g.ev y := by
  induction g generalizing f with
  | nil => simp [merge, Form.ev]
  | cons a g ih =>
    change (merge (credit a f) g).ev y = _
    rw [ih, ev_credit, Form.ev_cons]; ring

/-- `-W·f` merged into `acc` -/
def subScaled (acc : Form) (W : ℕ) (f : Form) : Form := merge acc (f.map fun p => (p.1, -((W : ℤ) * p.2)))

theorem ev_subScaled (acc : Form) (W : ℕ) (f : Form) (y : ℕ → ℝ) :
    (subScaled acc W f).ev y = acc.ev y - (W : ℝ) * f.ev y := by
  have : (f.map fun p => (p.1, -((W : ℤ) * p.2))) = Form.scale (-(W : ℤ)) f := by
    simp [Form.scale, neg_mul]
  rw [subScaled, ev_merge, this, Form.ev_scale]; push_cast; ring

/-- accumulation state: residual form and `∑ W_i b_i` -/
structure Acc where
  f : Form
  b : ℤ

/-- process the weighted descriptors -/
def run {D : Type} (rowOf : D → Option Ineq) : Acc → List (D × ℕ) → Option Acc
  | a, [] => some a
  | a, (d, W) :: rest =>
    match rowOf d with
    | none => none
    | some r => run rowOf ⟨subScaled a.f W r.f, a.b + W * r.b⟩ rest

/-- descriptor certificate -/
structure DCert (D : Type) where
  S : ℕ
  terms : List (D × ℕ)

/-- the check (`U = none`: `y ≥ 0`; `U = some u`: `0 ≤ y ≤ u`) -/
def dcheck {D : Type} (rowOf : D → Option Ineq) (goal : Form) (c : ℤ) (U : Option ℕ) (C : DCert D) : Bool :=
  decide (0 < C.S) &&
  match run rowOf ⟨Form.scale C.S goal, 0⟩ C.terms with
  | none => false
  | some a =>
    match U with
    | none => a.f.all (fun p => decide (p.2 ≤ 0)) && decide (C.S * c + a.b ≤ 0)
    | some u => decide (C.S * c + a.b + u * (a.f.map fun p => max 0 p.2).sum ≤ 0)

theorem run_sound {D : Type} (rowOf : D → Option Ineq) (y : ℕ → ℝ)
    (hrows : ∀ d r, rowOf d = some r → r.Holds y) :
    ∀ (terms : List (D × ℕ)) (a a' : Acc), run rowOf a terms = some a' →
      a.f.ev y + (a.b : ℝ) ≤ a'.f.ev y + (a'.b : ℝ) := by
  intro terms
  induction terms with
  | nil => intro a a' h; simp [run] at h; subst h; exact le_rfl
  | cons e rest ih =>
    intro a a' h
    obtain ⟨d, W⟩ := e
    simp only [run] at h
    cases hd : rowOf d with
    | none => rw [hd] at h; simp at h
    | some r =>
      rw [hd] at h
      have h1 := ih _ _ h
      simp only [ev_subScaled] at h1
      have hr := hrows d r hd
      unfold Ineq.Holds at hr
      have : (W : ℝ) * r.f.ev y ≤ (W : ℝ) * (r.b : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
      push_cast at h1
      linarith

theorem ev_le_of_nonpos (f : Form) (y : ℕ → ℝ) (hy0 : ∀ j, 0 ≤ y j) (h : ∀ p ∈ f, p.2 ≤ 0) : f.ev y ≤ 0 := by
  induction f with
  | nil => simp [Form.ev]
  | cons p f ih =>
    rw [Form.ev_cons]
    have h1 : (p.2 : ℝ) * y p.1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h p (by simp)) (hy0 _)
    linarith [ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem ev_le_box (f : Form) (y : ℕ → ℝ) (u : ℕ) (hy0 : ∀ j, 0 ≤ y j) (hyu : ∀ j, y j ≤ u) :
    f.ev y ≤ (u : ℝ) * (((f.map fun p => max 0 p.2).sum : ℤ) : ℝ) := by
  induction f with
  | nil => simp [Form.ev]
  | cons p f ih =>
    rw [Form.ev_cons]
    simp only [List.map_cons, List.sum_cons]
    push_cast
    have h1 : (p.2 : ℝ) * y p.1 ≤ (u : ℝ) * max 0 (p.2 : ℝ) := by
      have hm : (p.2 : ℝ) ≤ max 0 (p.2 : ℝ) := le_max_right _ _
      have hm0 : (0 : ℝ) ≤ max 0 (p.2 : ℝ) := le_max_left _ _
      calc (p.2 : ℝ) * y p.1 ≤ max 0 (p.2 : ℝ) * y p.1 := mul_le_mul_of_nonneg_right hm (hy0 _)
        _ ≤ max 0 (p.2 : ℝ) * u := mul_le_mul_of_nonneg_left (hyu _) hm0
        _ = (u : ℝ) * max 0 (p.2 : ℝ) := by ring
    push_cast at ih
    nlinarith [ih]

/-- Soundness of `dcheck`. -/
theorem dcheck_sound {D : Type} {rowOf : D → Option Ineq} {goal : Form} {c : ℤ} {U : Option ℕ} {C : DCert D}
    (hc : dcheck rowOf goal c U C = true) (y : ℕ → ℝ) (hy0 : ∀ j, 0 ≤ y j)
    (hyU : ∀ u, U = some u → ∀ j, y j ≤ u) (hrows : ∀ d r, rowOf d = some r → r.Holds y) :
    goal.ev y + (c : ℝ) ≤ 0 := by
  unfold dcheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hS, hm⟩ := hc
  have hS' : (0 : ℝ) < (C.S : ℝ) := by exact_mod_cast hS
  suffices h : (C.S : ℝ) * (goal.ev y + (c : ℝ)) ≤ 0 by
    by_contra hne
    rw [not_le] at hne
    have := mul_pos hS' hne
    linarith
  cases hr : run rowOf ⟨Form.scale C.S goal, 0⟩ C.terms with
  | none => rw [hr] at hm; simp at hm
  | some a =>
    rw [hr] at hm
    have h1 := run_sound rowOf y hrows C.terms _ _ hr
    simp only [Form.ev_scale] at h1
    push_cast at h1
    cases U with
    | none =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
      obtain ⟨hf, hcb⟩ := hm
      have h2 := ev_le_of_nonpos a.f y hy0 hf
      have h3 : ((C.S : ℤ) : ℝ) * (c : ℝ) + (a.b : ℝ) ≤ 0 := by exact_mod_cast hcb
      push_cast at h3
      nlinarith
    | some u =>
      simp only [decide_eq_true_eq] at hm
      have h2 := ev_le_box a.f y u hy0 (hyU u rfl)
      have h3 : ((C.S : ℤ) : ℝ) * (c : ℝ) + (a.b : ℝ) +
          ((u : ℤ) : ℝ) * (((a.f.map fun p => max 0 p.2).sum : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hm
      push_cast at h3 h2
      nlinarith

end Shortcut.W8T.Z
end
