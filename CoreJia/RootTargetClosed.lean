module
public import RootTargetSmallMinimum
public import RootTargetSingleBand
public import RootTargetProfile

@[expose] public section

-- cj_merge: transitive imports that the original version of a replaced module brought
@[expose] public section
noncomputable section
open Set
namespace CoreJiaRootClosed
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}
set_option maxHeartbeats 800000



end CoreJiaRootClosed

