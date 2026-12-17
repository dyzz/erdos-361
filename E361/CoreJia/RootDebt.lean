module

public import CoreJia.Contract
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section





noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace CoreJia
open Model

variable {q ℓ : ℕ} [NeZero q]
/-- An actual positive bottom clock with ZERO label, not an arbitrary label clock. -/
structure ZeroClock (X : Model q ℓ) where
  a : ℝ
  positive : 0 < a
  actual : a ∈ X.layers 0 0

namespace ZeroClock
variable {X : Model q ℓ}



end ZeroClock




end CoreJia
