module
public import CoreJia.Physical
public import Mathlib.Topology.Order.Monotone

@[expose] public section


@[expose] public section


/-! Actual attained first TOP clocks and exact birth bounds. No positive-mass
assumption is used to select the clock, and isolated endpoints are retained. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CoreJia.TopClock
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

variable {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)







end CoreJia.TopClock

