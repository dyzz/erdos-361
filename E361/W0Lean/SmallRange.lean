module
public import W0Lean.SingleBand
public import W0Lean.Closure

@[expose] public section


/-! The complete small-cutoff range, including the zero-time quotient and models
without positive times. Full W0 is consequently reduced to the 22 model corners. -/
noncomputable section
open Set
namespace Erdos361.W0SmallRange
open Erdos361.W0Contract Erdos361.W0Model Erdos361.W0QuotientModel
open Erdos361.W0Closure
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

/-- No specified minimum or zero-time-subgroup hypothesis is left in this theorem. -/
theorem small_mass_bound (hΩ : Admissible Ω) : SmallMassBound Ω := by
  intro d hd hdhi
  have hq := quotient_admissible hΩ
  have hz : ∀ g,(0:ℝ)∈quotientFiber hΩ g → g=0 :=
    fun g hg => (quotient_zero_iff hΩ g).mp hg
  have hh : prefixMass (quotientFiber hΩ) d≤envelope d := by
    by_cases hne : ∃ g t,t∈quotientFiber hΩ g ∧ 0<t
    · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hq hne
      exact Erdos361.W0SingleBand.w0_small_cutoff hq hz ha hroot hmin hd hdhi
    · exact no_positive_w0 hq hne d
  rwa [quotient_mass] at hh

/-- The single-band theorem in the original model, with no zero-time-subgroup premise. -/
theorem single_band_all (hΩ : Admissible Ω) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0<d) (hd2 : d≤1/2) (hda : d≤2*a) : prefixMass Ω d≤envelope d := by
  have hq := quotient_admissible hΩ
  have hz : ∀ g,(0:ℝ)∈quotientFiber hΩ g → g=0 :=
    fun g hg => (quotient_zero_iff hΩ g).mp hg
  have hqr : a∈quotientFiber hΩ (QuotientAddGroup.mk' (zeroSubgroup hΩ) σ) := ⟨σ,rfl,hroot⟩
  have hqm : ∀ g t,t∈quotientFiber hΩ g → 0<t → a≤t := by
    rintro g t ⟨q,hq,ht⟩ hpos
    exact hmin q t ht hpos
  have hh := Erdos361.W0SingleBand.w0_single_band hq hz ha hqr hqm hd hd2 hda
  rwa [quotient_mass] at hh

/-- With the small interval now proved, only the actual-model corner bounds
remain. This equivalence is still not a proof of those 22 bounds. -/
theorem w0_iff_corners : W0 Q ↔ ∀ Ω : Q → Set ℝ,Admissible Ω → CornerMassBounds Ω := by
  rw [w0_iff_small_and_corners]
  constructor
  · intro h Ω hΩ
    exact (h Ω hΩ).2
  · intro h Ω hΩ
    exact ⟨small_mass_bound hΩ,h Ω hΩ⟩

end Erdos361.W0SmallRange
