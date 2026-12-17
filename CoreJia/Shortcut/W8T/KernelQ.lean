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


/-! # W8T: merge-based rational Farkas kernel (descriptor rows)

Rational copy of `FarkasZ` + `Kernel`: sparse forms with `ℚ` coefficients, rows from descriptors, weights `W_i ∈ ℚ≥0`
(here `DCert.S` is unused, i.e. `1`), residual accumulated by merging; box check `0 ≤ y ≤ u`. -/

set_option autoImplicit false

namespace Shortcut.W8T.Q

/-- sparse integer linear form -/
abbrev Form := List (ℕ × ℚ)

namespace Form
/-- real value of a sparse form at `y` -/
noncomputable def ev (f : Form) (y : ℕ → ℝ) : ℝ := (f.map fun p => (p.2 : ℝ) * y p.1).sum
/-- scalar multiple -/
def scale (w : ℚ) (f : Form) : Form := f.map fun p => (p.1, w * p.2)

theorem ev_cons (p : ℕ × ℚ) (f : Form) (y : ℕ → ℝ) : ev (p :: f) y = (p.2 : ℝ) * y p.1 + ev f y := by
  simp [ev]
theorem ev_append (f g : Form) (y : ℕ → ℝ) : ev (f ++ g) y = ev f y + ev g y := by
  simp [ev]
theorem ev_scale (w : ℚ) (f : Form) (y : ℕ → ℝ) : ev (scale w f) y = (w : ℝ) * ev f y := by
  induction f with
  | nil => simp [ev, scale]
  | cons p f ih =>
    have : scale w (p :: f) = (p.1, w * p.2) :: scale w f := rfl
    rw [this, ev_cons, ev_cons, ih]; push_cast; ring


end Form

/-- an inequality `f · y ≤ b` -/
structure Ineq where
  f : Form
  b : ℚ

/-- the inequality holds at `y` -/
def Ineq.Holds (r : Ineq) (y : ℕ → ℝ) : Prop := r.f.ev y ≤ (r.b : ℝ)



/-- merge two sparse forms, adding equal indices -/
def merge : Form → Form → Form
  | [], g => g
  | f, [] => f
  | a :: f, b :: g =>
    if a.1 < b.1 then a :: merge f (b :: g)
    else if b.1 < a.1 then b :: merge (a :: f) g
    else (a.1, a.2 + b.2) :: merge f g
termination_by f g => f.length + g.length

theorem ev_merge (f g : Form) (y : ℕ → ℝ) : (merge f g).ev y = f.ev y + g.ev y := by
  induction f, g using merge.induct with
  | case1 g => simp [merge, Form.ev]
  | case2 f hf => cases f with
    | nil => simp [merge, Form.ev]
    | cons a f => simp [merge, Form.ev]
  | case3 a f b g h ih =>
    rw [merge, if_pos h, Form.ev_cons, ih]; simp only [Form.ev_cons]; ring
  | case4 a f b g h h' ih =>
    rw [merge, if_neg h, if_pos h', Form.ev_cons, ih]; simp only [Form.ev_cons]; ring
  | case5 a f b g h h' ih =>
    rw [merge, if_neg h, if_neg h', Form.ev_cons, ih]; simp only [Form.ev_cons]
    have : a.1 = b.1 := by omega
    rw [this]; push_cast; ring

/-- `-W·f` merged into `acc` -/
def subScaled (acc : Form) (W : ℚ) (f : Form) : Form := merge acc (f.map fun p => (p.1, -(W * p.2)))

theorem ev_subScaled (acc : Form) (W : ℚ) (f : Form) (y : ℕ → ℝ) :
    (subScaled acc W f).ev y = acc.ev y - (W : ℝ) * f.ev y := by
  have : (f.map fun p => (p.1, -(W * p.2))) = Form.scale (-W) f := by
    simp [Form.scale, neg_mul]
  rw [subScaled, ev_merge, this, Form.ev_scale]; push_cast; ring

/-- accumulation state: residual form and `∑ W_i b_i` -/
structure Acc where
  f : Form
  b : ℚ

/-- process the weighted descriptors -/
def run {D : Type} (rowOf : D → Option Ineq) : Acc → List (D × ℚ) → Option Acc
  | a, [] => some a
  | a, (d, W) :: rest =>
    if 0 ≤ W then
      match rowOf d with
      | none => none
      | some r => run rowOf ⟨subScaled a.f W r.f, a.b + W * r.b⟩ rest
    else none

/-- descriptor certificate -/
structure DCert (D : Type) where
  S : ℕ
  terms : List (D × ℚ)

/-- the check (`U = none`: `y ≥ 0`; `U = some u`: `0 ≤ y ≤ u`) -/
def dcheck {D : Type} (rowOf : D → Option Ineq) (goal : Form) (c : ℚ) (U : Option ℕ) (C : DCert D) : Bool :=
  decide (0 < C.S) &&
  match run rowOf ⟨Form.scale C.S goal, 0⟩ C.terms with
  | none => false
  | some a =>
    match U with
    | none => a.f.all (fun p => decide (p.2 ≤ 0)) && decide (C.S * c + a.b ≤ 0)
    | some u => decide (C.S * c + a.b + u * (a.f.map fun p => max 0 p.2).sum ≤ 0)

theorem run_sound {D : Type} (rowOf : D → Option Ineq) (y : ℕ → ℝ)
    (hrows : ∀ d r, rowOf d = some r → r.Holds y) :
    ∀ (terms : List (D × ℚ)) (a a' : Acc), run rowOf a terms = some a' →
      a.f.ev y + (a.b : ℝ) ≤ a'.f.ev y + (a'.b : ℝ) := by
  intro terms
  induction terms with
  | nil => intro a a' h; simp [run] at h; subst h; exact le_rfl
  | cons e rest ih =>
    intro a a' h
    obtain ⟨d, W⟩ := e
    simp only [run] at h
    by_cases hW : 0 ≤ W
    swap
    · rw [if_neg hW] at h; simp at h
    rw [if_pos hW] at h
    cases hd : rowOf d with
    | none => rw [hd] at h; simp at h
    | some r =>
      rw [hd] at h
      have h1 := ih _ _ h
      simp only [ev_subScaled] at h1
      have hr := hrows d r hd
      unfold Ineq.Holds at hr
      have : (W : ℝ) * r.f.ev y ≤ (W : ℝ) * (r.b : ℝ) := mul_le_mul_of_nonneg_left hr (by exact_mod_cast hW)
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
    f.ev y ≤ (u : ℝ) * (((f.map fun p => max 0 p.2).sum : ℚ) : ℝ) := by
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
theorem dcheck_sound {D : Type} {rowOf : D → Option Ineq} {goal : Form} {c : ℚ} {U : Option ℕ} {C : DCert D}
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
      have h3 : ((C.S : ℚ) : ℝ) * (c : ℝ) + (a.b : ℝ) ≤ 0 := by exact_mod_cast hcb
      push_cast at h3
      nlinarith
    | some u =>
      simp only [decide_eq_true_eq] at hm
      have h2 := ev_le_box a.f y u hy0 (hyU u rfl)
      have h3 : ((C.S : ℚ) : ℝ) * (c : ℝ) + (a.b : ℝ) +
          ((u : ℚ) : ℝ) * (((a.f.map fun p => max 0 p.2).sum : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hm
      push_cast at h3 h2
      nlinarith

end Shortcut.W8T.Q
