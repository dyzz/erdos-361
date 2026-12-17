module
public import Erdos361Final.BetaReturnRoots

@[expose] public section


/-! A usable continuation with every physical-realization obligation visible.
The analytic profile theorem alone does not establish the physical branch. -/
noncomputable section
open Set
namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations

/-- One common profile realizes the original prefix for all cutoffs up to 1/2. -/
structure ReturnWindowWitness {e : ℕ} [NeZero (2^e)]
    (Ω : ZMod (2^e) → Set ℝ) (a : ℝ) where
  profile : ReturnWindow.Profile a
  mass : ∀ d : ℝ, 0<d → d≤1/2 →
    prefixMass Ω d=profile.E d+profile.O d















end Erdos361.Final
