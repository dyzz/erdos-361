module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


/-! A continuous primitive cannot rise above zero when its integrand is
nonpositive wherever that primitive is positive. No differentiability premise. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0IntegralBarrier

theorem primitive_nonpos {f : ℝ → ℝ}
    (hi : ∀ a b,IntervalIntegrable f volume a b) {R : ℝ} (hR : 0≤R)
    (h : ∀ t∈Icc 0 R, 0<(∫ x in 0..t,f x) → f t≤0) :
    (∫ x in 0..R,f x)≤0 := by
  let F : ℝ → ℝ := fun t => ∫ x in 0..t,f x
  have hc : Continuous F := intervalIntegral.continuous_primitive hi 0
  let S : Set ℝ := Icc 0 R ∩ {t | F t≤0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  have hne : S.Nonempty := ⟨0,⟨le_rfl,hR⟩,by simp [F]⟩
  obtain ⟨u,hu⟩ := hS.exists_isGreatest hne
  have hu0 : 0≤u := hu.1.1.1
  have huR : u≤R := hu.1.1.2
  have huF : F u≤0 := hu.1.2
  have hpos : ∀ x∈Icc u R,x≠u → 0<F x := by
    intro x hx hxu
    by_contra hn
    have hxS : x∈S := ⟨⟨hu0.trans hx.1,hx.2⟩,le_of_not_gt hn⟩
    have hxu' : x≤u := hu.2 hxS
    exact hxu (le_antisymm hxu' hx.1)
  have hle : (∫ x in u..R,f x)≤0 := by
    have hh : f≤ᵐ[volume.restrict (Icc u R)] (fun _ => (0:ℝ)) := by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [volume.ae_ne u] with x hxu
      intro hx
      exact h x ⟨hu0.trans hx.1,hx.2⟩ (hpos x hx hxu)
    have hh' := intervalIntegral.integral_mono_ae_restrict huR (hi u R)
      (intervalIntegrable_const (c := (0:ℝ))) hh
    simpa using hh'
  have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u R)
  change (∫ x in 0..u,f x)≤0 at huF
  linarith

end Erdos361.W0IntegralBarrier
