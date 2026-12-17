module
public import Erdos361Final.Majority.Topology

@[expose] public section


set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Erdos361.Final.Majority
open Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- Every non-base word in the observation prefix lies at an original majority time. -/
theorem generated_prefix_location {Ω K : Q → Set ℝ} {η : Q}
    (hΩ : TargetAdmissible Ω η) {d : ℝ} (hK : ∀ g, K g ⊆ majorityTimes Ω d)
    {g : Q} {t : ℝ} (ht : t ∈ generated Ω K η g) (htd : t≤d) :
    t ∈ base Ω η g ∨ t ∈ majorityTimes Ω d := by
  obtain ⟨n,h,a,b,ha,hb,rfl⟩ := mem_iUnion.mp ht
  rcases n with _ | n
  · rcases ha with ⟨rfl,rfl⟩
    exact Or.inl (by simpa using hb)
  rcases n with _ | n
  · have ha' := hK h (sums_single.mp ha)
    have hb' := base_original hΩ hb
    exact Or.inr ⟨⟨by linarith [ha'.1.1,hΩ.nonnegative (g-h) b hb'],htd⟩,
      dense_translate hΩ ha'.2 hb'⟩
  · have hf := sums_full hΩ hK (by omega) ha
    have hb' := base_original hΩ hb
    have hfull (k : Q) : a+b ∈ Ω k := by
      simpa using hΩ.additive (k-(g-h)) (g-h) a b (hf _) hb'
    exact Or.inr ⟨⟨hΩ.nonnegative 0 (a+b) (hfull 0),htd⟩,full_dense hfull⟩






end Erdos361.Final.Majority
