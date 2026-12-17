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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

@[expose] public section
open Finset
namespace Shortcut.W8LOW.WL.CoreJiaRootAudit

/-- Scalar repair: shift both inputs, then use monotonicity to restore one shift. -/
theorem shifted_superadditive
    (H : ℝ → ℝ) (B c x y : ℝ)
    (hnonneg : ∀ t, 0 ≤ H t) (hmono : Monotone H)
    (hzero : ∀ t, t ≤ 0 → H t = 0)
    (hsuper : ∀ u v, 0 ≤ u → 0 ≤ v → u+v ≤ B → H u+H v ≤ H (u+v))
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ B) :
    H (x-c)+H (y-c) ≤ H (x+y-c) := by
  by_cases hxc : 0 ≤ x-c
  · by_cases hyc : 0 ≤ y-c
    · exact (hsuper (x-c) (y-c) hxc hyc (by linarith)).trans
        (hmono (by linarith))
    · rw [hzero (y-c) (by linarith),add_zero]
      exact hmono (by linarith)
  · rw [hzero (x-c) (by linarith),zero_add]
    exact hmono (by linarith)

/-- All integer multiples consume the SAME base window; no label-generation premise is added. -/
theorem all_multiple_windows
    (H : ℝ → ℝ) (B a x y : ℝ) (n : ℕ)
    (hnonneg : ∀ t, 0 ≤ H t) (hmono : Monotone H)
    (hzero : ∀ t, t ≤ 0 → H t = 0)
    (hsuper : ∀ u v, 0 ≤ u → 0 ≤ v → u+v ≤ B → H u+H v ≤ H (u+v))
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ B) :
    (∑ j ∈ range n, H (x-j*a))+(∑ j ∈ range n, H (y-j*a)) ≤
      ∑ j ∈ range n, H (x+y-j*a) := by
  rw [← sum_add_distrib]
  exact sum_le_sum (fun j _ => shifted_superadditive H B ((j:ℝ)*a) x y
    hnonneg hmono hzero hsuper (mul_nonneg (Nat.cast_nonneg j) ha) hx hy hxy)

/-- The sum in the repair is exactly the multiple window, with no mass error. -/
theorem telescope_window (F : ℝ → ℝ) (a t : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (F (t-j*a)-F (t-j*a-a))) = F t-F (t-n*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    have he : t-(n:ℝ)*a-a=t-(n+1:ℕ)*a := by push_cast; ring
    rw [he]
    ring
end Shortcut.W8LOW.WL.CoreJiaRootAudit
