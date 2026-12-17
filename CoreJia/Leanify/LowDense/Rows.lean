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


/-! merged module `Leanify.LowDense.Rows` (cj_cluster): `Leanify.LowDense.Words`, `Leanify.LowDense.Rows` -/

section
-- from `Leanify.LowDense.Words`
set_option autoImplicit false
noncomputable section

namespace Leanify.LowDense

/-- A finite weighted family of words. -/
abbrev Dist := List (ℝ × List ℕ)

/-- Weighted average of a word functional. -/
def E (D : Dist) (f : List ℕ → ℝ) : ℝ := (D.map (fun p => p.1 * f p.2)).sum

/-- Sum of a letter weight along a word. -/
def zsum (z : ℕ → ℝ) (x : List ℕ) : ℝ := (x.map z).sum

/-- A probability distribution on words of letters `1..I`, letter sum `m`, with every
letter having expected count `c`. -/
structure Good (m I : ℕ) (c : ℝ) (D : Dist) : Prop where
  nonneg : ∀ p ∈ D, 0 ≤ p.1
  total : E D (fun _ => 1) = 1
  letters : ∀ p ∈ D, ∀ a ∈ p.2, 1 ≤ a ∧ a ≤ I
  sum : ∀ p ∈ D, p.2.sum = m
  uniform : ∀ z : ℕ → ℝ, E D (zsum z) = c * ∑ i ∈ Finset.range I, z (i + 1)










/-! ### Building blocks -/































end Leanify.LowDense
end
end

section
-- from `Leanify.LowDense.Rows`
set_option autoImplicit false
noncomputable section

namespace Leanify.LowDense

/-- Letters are positive-mass layers `1..m`, and the grade sum reaches `m`. -/
def LetterOK (m : ℕ) (L : ℕ → ℝ) (x : List ℕ) : Prop :=
  (∀ a ∈ x, 1 ≤ a ∧ a ≤ m ∧ 0 < L a) ∧ m ≤ x.sum

structure Rows (m : ℕ) (d g : ℝ) (L : ℕ → ℝ) : Prop where
  m_pos : 1 ≤ m
  d_pos : 0 < d
  d_le : d ≤ 1 / 4
  g_nonneg : 0 ≤ g
  g_lt : g < d / 2
  bottom : L 0 = d - g
  nonneg : ∀ i, 0 ≤ L i
  anti : ∀ i j, i ≤ j → j ≤ m → L j ≤ L i
  top : L m = 0
  birth : ∀ x, LetterOK m L x → 1 - 2 * g ≤ zsum (fun i => d - L i) x
  word : ∀ x, LetterOK m L x → min ((x.length : ℝ) * d) 1 - g ≤ zsum (fun i => d - L i) x

end Leanify.LowDense
end
end
