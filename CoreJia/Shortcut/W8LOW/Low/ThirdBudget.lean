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


/-! # W8LOW: lem:cj-d23-thirdbudget (arithmetic part)

The four lower bounds for `S(d)` from the ladders `U_7`, `U_10`, `U_3` (constructions section) are hypotheses;
the piecewise comparison of the proof is formalized. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

/-- **lem:cj-d23-thirdbudget**: on `[2/7, 1/3]`, `S(d) ≥ 12d/67` and `S(d) ≥ d - 1/4`, given
`S ≥ 3/56` (`U_7`, `d ≥ 2/7`), `S ≥ d - 27/110` on `[3/11, 3/10]` and `S ≥ 3/55` for `d ≥ 3/10` (`U_10`),
and `S ≥ d - 1/4` (`U_3`). Equality `12d/67 = 3/55 = d - 1/4` at `d = 67/220`. -/
theorem thirdbudget (S d : ℝ) (hd1 : 2 / 7 ≤ d) (hd2 : d ≤ 1 / 3) (h7 : 3 / 56 ≤ S)
    (h10a : 3 / 11 ≤ d → d ≤ 3 / 10 → d - 27 / 110 ≤ S) (h10b : 3 / 10 ≤ d → 3 / 55 ≤ S)
    (h3 : d - 1 / 4 ≤ S) : 12 / 67 * d ≤ S ∧ d - 1 / 4 ≤ S := by
  refine ⟨?_, h3⟩
  rcases le_or_gt d (921 / 3080) with h1 | h1
  · linarith
  rcases le_or_gt d (3 / 10) with h2 | h2
  · have := h10a (by linarith) h2; linarith
  rcases le_or_gt d (67 / 220) with h4 | h4
  · have := h10b h2.le; linarith
  · linarith


end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.thirdbudget
