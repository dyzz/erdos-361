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

/-! Explicit functional interface. Only the original-root window is
superadditive. Real-model realization for nonzero targets is still a separate
geometric obligation; no certificate is assumed as an axiom. -/
noncomputable section
namespace Erdos361.BearingGap
structure Profile (a : ℝ) (G : ℝ → ℝ) : Prop where
  a_pos : 0 < a
  a_half : a ≤ 1/2
  nonneg : ∀ t, 0 ≤ G t
  upper : ∀ t, t ≤ 1 → G t ≤ 1/2
  nonpos : ∀ t, t ≤ 0 → G t = 0
  minimum : G a = 0
  mono : ∀ x y, x ≤ y → G x - G y ≤ 0
  lip : ∀ x y, x ≤ y → G y - G x ≤ y-x
  reflection : ∀ t, 0 ≤ t → t ≤ 1 → G (1-t)-G t = 1/2-t
  window_sum : ∀ x y, 0≤x → 0≤y → x+y≤1 →
    G x-G (x-a)+G y-G (y-a)-G (x+y)+G (x+y-a) ≤ 0
  window_mono : ∀ (n : ℕ) x y, x≤y →
    G x-G (x-n*a)-G y+G (y-n*a) ≤ 0
  prefix_sum : ∀ x y, a≤x → a≤y → G x+G y-G (x+y)+G (2*a) ≤ 0
  prefix_iterated : ∀ (n : ℕ) x, a≤x → n*G x-G (n*x)+G (n*a) ≤ 0
  anchored_sum : ∀ (r s : ℕ) x y, r*a≤x → s*a≤y →
    G x+G y-G (r*a)-G (s*a)-G (x+y)+G ((r+s)*a) ≤ 0
  dilate_slice : ∀ (n s : ℕ) x y, x≤y →
    n*G y-n*G x-G (n*y+s*a)+G (n*x+s*a) ≤ 0
  satellite_sum : ∀ (r n : ℕ) x y z, x≤y → G x<G y → r*a≤z →
    G y-G x+n*G z-n*G (r*a)-G (y+n*z)+G (x+n*(r*a)) ≤ 0

def D : ℝ := 23/60
def S0 : ℝ := 1/12
structure FarTemplates (G : ℝ → ℝ) : Prop where
  hole3 : G (1/3)-G (1/4) ≤ 1/12-1/156
  hole5 : G (1/5)-G (1/6) ≤ 1/30-1/1230
  hole8 : G (1/8)-G (1/9) ≤ 1/72-1/5544
end Erdos361.BearingGap
