module
public import CoreJia.PrefixPrice
public import CoreJia.DenseWordBudget

@[expose] public section


@[expose] public section


/-! A common birth price from all actual points of the original layered model.
The auxiliary alphabet adds one artificial TOP letter of the conductor budget.
Every crossing word is checked using actual capped layer addition and the
original target exclusion. No layer minimum, positive mass, or price premise
is assumed. Empty layers and isolated zero-time points remain in the model. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CoreJia.DenseBirthPrice
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open PrefixPrice


variable {q ℓ : ℕ} [NeZero q]

/-- All actual points on every original grade, without a cutoff restriction. -/
structure ActualLetter (X : Model q ℓ) where
  grade : ℕ
  le_top : grade ≤ ℓ-1
  time : ℝ
  label : ZMod q
  mem : time ∈ X.layers grade label





















end CoreJia.DenseBirthPrice

