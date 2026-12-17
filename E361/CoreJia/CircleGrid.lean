module

public import CoreJia.CircleCapacity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section





/-! A prime mesh proof of the circle sumset inequality. -/

noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped Pointwise Topology BigOperators

namespace CoreJia.CircleCapacity

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩














end CoreJia.CircleCapacity

namespace CoreJia


end CoreJia
