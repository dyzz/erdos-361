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
public import Erdos361Final.Models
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


set_option autoImplicit false
noncomputable section
open Set
namespace Erdos361.A5Payment
open Erdos361.Final
variable {Q : Type*} [AddCommGroup Q]
variable {η : Q} {D : ℕ → Q → Set ℝ}

/-- The actual zeroth layer is additive, including all zero-time labels. -/
theorem zero_additive (hD : Layered 4 η D) {g h : Q} {s t : ℝ}
    (hs : s ∈ D 0 g) (ht : t ∈ D 0 h) : s+t ∈ D 0 (g+h) := by
  simpa using hD.additive 0 0 (by omega) (by omega) g h s t hs ht

/-- An actual top point produces a missing point with its actual difference label. -/
theorem top_anchor (hD : Layered 4 η D) {g : Q} {u : ℝ}
    (hu : u ∈ D 4 g) : 1-u ∉ D 0 (η-g) := by
  intro ht
  have h := hD.additive 0 4 (by omega) (by omega) (η-g) g (1-u) u ht hu
  have he : 1-u+u = (1:ℝ) := by ring
  exact hD.avoids (by simpa [he] using h)

/-- Positive time dilation preserves the entire actual ordinary object. -/
theorem scale_zero (hD : Layered 4 η D) {T : ℝ} (hT : 0<T)
    {ζ : Q} (hmiss : T ∉ D 0 ζ) :
    TargetAdmissible (fun g => {t : ℝ | T*t ∈ D 0 g}) ζ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g t ht
    have hh := hD.nonnegative 0 (by omega) g (T*t) ht
    exact nonneg_of_mul_nonneg_right hh hT
  · intro g
    exact (hD.closed 0 (by omega) g).preimage (continuous_const.mul continuous_id)
  · simpa using hD.origin
  · intro g h s t hs ht
    simpa only [Set.mem_setOf_eq, mul_add] using zero_additive hD hs ht
  · simpa using hmiss

/-- Repeating one actual point four times, with no quotient or average label. -/
theorem four_repeat (hD : Layered 4 η D) {g : Q} {u : ℝ}
    (hu : u ∈ D 1 g) : 4*u ∈ D 4 (4 • g) := by
  have h2 : u+u ∈ D 2 (g+g) := by
    simpa using hD.additive 1 1 (by omega) (by omega) g g u u hu hu
  have h4 := hD.additive 2 2 (by omega) (by omega) (g+g) (g+g) (u+u) (u+u) h2 h2
  have hlabel : 4 • g = (g+g)+(g+g) := by
    simp only [show 4 = 2+2 from rfl, add_nsmul, two_nsmul]
  simpa [hlabel, show 4*u=(u+u)+(u+u) by ring] using h4

/-- The rank dictionary for the actual four-label comparison object. -/
def fourRank (z : ZMod 4) : ℕ := if z=0 then 0 else if z=2 then 4 else 2

theorem fourRank_le (z : ZMod 4) : fourRank z ≤ 4 := by
  fin_cases z <;> decide

theorem fourRank_add (z w : ZMod 4) :
    fourRank (z+w) ≤ min (fourRank z+fourRank w) 4 := by
  fin_cases z <;> fin_cases w <;> decide

/-- A full-axis ordinary object on Q×C4, not just a prefix assignment. -/
def fourObject (D : ℕ → Q → Set ℝ) (g : Q × ZMod 4) : Set ℝ :=
  D (fourRank g.2) g.1

theorem fourObject_admissible (hD : Layered 4 η D) :
    TargetAdmissible (fourObject D) (η,2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g t ht
    exact hD.nonnegative _ (fourRank_le _) _ _ ht
  · intro g
    exact hD.closed _ (fourRank_le _) _
  · simpa [fourObject, fourRank] using hD.origin
  · intro g h s t hs ht
    have hadd := hD.additive _ _ (fourRank_le g.2) (fourRank_le h.2) g.1 h.1 s t hs ht
    exact hD.nested _ _ (fourRank_add g.2 h.2) (Nat.min_le_right _ _) _ hadd
  · change 1 ∉ D (fourRank 2) η
    have hr : fourRank 2 = 4 := by decide
    simpa [hr] using hD.avoids

/-- Equality of closed prefix masses under actual label containment. -/
theorem prefixMass_layer_mono [Fintype Q] (hD : Layered 4 η D)
    {i j : ℕ} (hij : i≤j) (hj : j≤4) (d : ℝ) :
    Erdos361.W0Contract.prefixMass (D j) d ≤ Erdos361.W0Contract.prefixMass (D i) d := by
  unfold Erdos361.W0Contract.prefixMass Erdos361.W0Contract.intervalMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro g _
  apply ENNReal.toReal_mono
  · exact (Erdos361.W0Foundations.intervalMass_lt_top _ _).ne
  · apply MeasureTheory.measure_mono
    exact Set.inter_subset_inter_left _ (hD.nested i j hij hj g)

#print axioms top_anchor
#print axioms scale_zero
#print axioms four_repeat
#print axioms fourObject_admissible
end Erdos361.A5Payment
