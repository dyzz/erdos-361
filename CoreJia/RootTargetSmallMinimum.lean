module
public import RootTargetWindowEstimates
public import W0Lean.QuadraticGrowth
public import RootTargetQuotient

@[expose] public section


/-! merged module `RootTargetSmallMinimum` (cj_cluster): `RootTargetWindowIntegral`, `RootTargetTerminalMass`, `RootTargetSmallMinimum` -/

section
-- from `RootTargetWindowIntegral`
@[expose] public section


/-! The integral of the actual normalized window and its endpoint value. -/
noncomputable section
open MeasureTheory Set
namespace CoreJiaRootWindowIntegral
open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open CoreJiaRootWindows CoreJiaRootReflection CoreJiaRootWindowEstimates
open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}







end CoreJiaRootWindowIntegral
end
end
end

section
-- from `RootTargetTerminalMass`
@[expose] public section


/-! The terminal-window mass estimate, proved by two explicit integral bounds. -/
noncomputable section
open MeasureTheory Set
namespace CoreJiaRootTerminalMass
open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open CoreJiaRootWindowEstimates CoreJiaRootWindowIntegral


open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}


end CoreJiaRootTerminalMass
end
end
end

section
-- from `RootTargetSmallMinimum`
@[expose] public section


/-! The small-minimum estimate used at the 22 corners, from actual model mass. -/
noncomputable section
open MeasureTheory Set
namespace CoreJiaRootSmallMinimum
open Erdos361.W0Contract CoreJiaRootCompletion Erdos361.W0Foundations
open CoreJiaRootWindowEstimates CoreJiaRootWindowIntegral CoreJiaRootTerminalMass
open CoreJiaRootWindows
open Erdos361.Final
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}




end CoreJiaRootSmallMinimum
end
end
end
