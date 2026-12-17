module
public import CoreJia.TopClock
public import CoreJia.FinitePrefix
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


@[expose] public section


/-! Actual mixed-word budgets under the original full-label conductor.
Every letter is an actual closed prefix; repeated grades retain multiplicity.
The real sumset grows by the proved finite-label baseline, and its target
reflection shares one finite container with the original bottom prefix. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.DenseWordBudget
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth

variable {q ℓ : ℕ} [NeZero q]















end CoreJia.DenseWordBudget

