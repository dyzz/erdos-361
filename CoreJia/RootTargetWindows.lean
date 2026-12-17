module

public import RootTargetReflection
public import RootTargetTruncation
public import RootTargetGeometry

@[expose] public section


@[expose] public section


/-! Actual anchor translations and window monotonicity.  The mass function in
these statements is computed from the Borel completion of the original model. -/
noncomputable section
open MeasureTheory Set
namespace CoreJiaRootWindows
open Erdos361.W0Contract Erdos361.W0Foundations
open CoreJiaRootCompletion Erdos361.Final CoreJiaRootReflection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν : Q}



theorem multiple_mem (hΩ : TargetAdmissible Ω ν) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (n : ℕ) : (n:ℝ)*a ∈ Ω (n • σ) :=
  CoreJiaRootGeometry.multiple_mem ⟨hΩ.origin,hΩ.additive,hΩ.avoids⟩ ha n
















end CoreJiaRootWindows

