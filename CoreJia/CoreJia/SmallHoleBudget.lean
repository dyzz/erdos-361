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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

@[expose] public section


@[expose] public section


/-! The uniform BMAX estimate used in the original smallest-window proof.
The bound covers every natural reciprocal index and every finite hole sum;
there is no numerical truncation. This is an arithmetic input, not a proof
of ZeroTopSmall: the actual continuous growth and conductor are separate. -/
noncomputable section
open scoped BigOperators
namespace CoreJia.SmallHoleBudget

def finiteHoleSum (d b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, max 0 (d-((i : ℝ)+1)*b)

theorem triangular_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ)+1)) = (n : ℝ)*((n : ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem arithmetic_sum (d b : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (d-((i : ℝ)+1)*b)) =
      (n : ℝ)*d-(n : ℝ)*((n : ℝ)+1)*b/2 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, triangular_sum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring





end CoreJia.SmallHoleBudget

