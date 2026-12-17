module
public import W0Lean.FiniteKneser
public import W0Lean.CompactKneser
public import W0Lean.PeriodKneser

@[expose] public section

-- Erdos361Final.BetaFiniteDoubledKneser
section
noncomputable section
open scoped Pointwise
namespace Erdos361.Final.AllRootFinite





end Erdos361.Final.AllRootFinite
end
end

-- Erdos361Final.BetaCompactDoubledKneser
section
noncomputable section
open MeasureTheory Metric Set Filter
open scoped Pointwise Topology
namespace Erdos361.Final.AllRootCompact
open Erdos361.W0CircleGrid Erdos361.W0CompactKneser Erdos361.Final.AllRootFinite
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]






end Erdos361.Final.AllRootCompact
end
end

-- Erdos361Final.BetaPeriodDoubledKneser
section
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace Erdos361.Final.AllRootPeriod
open Erdos361.W0CompactKneser
variable {Q:Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]
variable {T:ℝ} [Fact (0<T)]




end Erdos361.Final.AllRootPeriod
end
end
