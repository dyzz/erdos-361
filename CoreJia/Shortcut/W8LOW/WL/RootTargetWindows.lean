module

public import Shortcut.W8LOW.WL.RootTargetReflection
public import Shortcut.W8LOW.WL.RootTargetTruncation
public import Shortcut.W8LOW.WL.RootTargetGeometry

@[expose] public section


@[expose] public section


/-! Actual anchor translations and window monotonicity.  The mass function in
these statements is computed from the Borel completion of the original model. -/
noncomputable section
open MeasureTheory Set
namespace Shortcut.W8LOW.WL.CoreJiaRootWindows
open Erdos361.W0Contract Erdos361.W0Foundations
open CoreJiaRootCompletion Erdos361.Final CoreJiaRootReflection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν : Q}

theorem mass_zero_below_minimum (hΩ : TargetAdmissible Ω ν) {a d : ℝ}
    (hmin : ∀ g t, t ∈ Ω g → 0 < t → a ≤ t) (hd : d ≤ a) :
    prefixMass Ω d = 0 := by
  have hf : ∀ g : Q, intervalMass (Ω g) d = 0 := by
    intro g
    have hsub : Ω g ∩ Set.Icc 0 d ⊆ ({0,a} : Set ℝ) := by
      intro t ht
      by_cases he : t=0
      · simp [he]
      · have hpos : 0<t := lt_of_le_of_ne (hΩ.nonnegative g t ht.1) (Ne.symm he)
        have heq : t=a := le_antisymm (ht.2.2.trans hd) (hmin g t ht.1 hpos)
        simp [heq]
    have hz : volume (Ω g ∩ Set.Icc 0 d) = 0 := by
      apply le_antisymm _ zero_le
      have hp : volume ({0,a} : Set ℝ) = 0 := ((Set.finite_singleton a).insert 0).measure_zero volume
      exact (measure_mono hsub).trans_eq hp
    simp [intervalMass,hz]
  simp [prefixMass,hf]

theorem mass_at_minimum (hΩ : TargetAdmissible Ω ν) {a : ℝ} (ha : a≤1/2)
    (hmin : ∀ g t, t∈Ω g → 0<t → a≤t) : prefixMass (completed Ω ν) a=0 := by
  rw [completed_mass hΩ ha]
  exact mass_zero_below_minimum hΩ hmin le_rfl

theorem multiple_mem (hΩ : TargetAdmissible Ω ν) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (n : ℕ) : (n:ℝ)*a ∈ Ω (n • σ) :=
  CoreJiaRootGeometry.multiple_mem ⟨hΩ.origin,hΩ.additive,hΩ.avoids⟩ ha n

theorem occupancy_nonneg (g : Q) (t : ℝ) : 0 ≤ occupancy Ω ν g t := by
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) t




theorem density_negative (hΩ : TargetAdmissible Ω ν) {t : ℝ} (ht : t<0) : density Ω ν t=0 := by
  have hh : ∀ g : Q, occupancy Ω ν g t=0 := by
    intro g
    have hn : t ∉ completed Ω ν g := fun h => (not_le_of_gt ht) (completed_nonnegative hΩ h)
    simp [occupancy,hn]
  simp [density,hh]

theorem mass_nonpos {t : ℝ} (ht : t≤0) : prefixMass (completed Ω ν) t=0 := by
  simp [prefixMass,intervalMass_nonpos _ ht]

/-- Integral representation including negative arguments, where the actual
prefix and its integral both vanish. -/
theorem mass_integral_all (hΩ : TargetAdmissible Ω ν) (t : ℝ) :
    prefixMass (completed Ω ν) t = ∫ x in 0..t, density Ω ν x := by
  by_cases ht : 0≤t
  · exact mass_integral hΩ ht
  have ht' : t≤0 := le_of_not_ge ht
  rw [mass_nonpos ht']
  have hh : (∫ x in 0..t, density Ω ν x) = ∫ _x in 0..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro hi
    rw [Set.uIoc_of_ge ht'] at hi
    exact density_negative hΩ (lt_of_le_of_ne hi.2 hx)
  simpa using hh.symm

theorem slice_integral (hΩ : TargetAdmissible Ω ν) (x y : ℝ) :
    prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x =
      ∫ t in x..y, density Ω ν t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hΩ 0 x) (density_integrable hΩ x y)
  rw [mass_integral_all hΩ,mass_integral_all hΩ]
  linarith

theorem mass_le_half (hΩ : TargetAdmissible Ω ν) {t : ℝ} (ht : t≤1) :
    prefixMass (completed Ω ν) t ≤ 1/2 := by
  calc prefixMass (completed Ω ν) t ≤ prefixMass (completed Ω ν) 1 :=
      prefixMass_mono _ ht
    _ = 1/2 := mass_one hΩ

theorem density_completed_anchor (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs : s∈completed Ω ν σ) (t : ℝ) : density Ω ν t ≤ density Ω ν (t+s) := by
  classical
  have hrow : ∀ g : Q, occupancy Ω ν g t ≤ occupancy Ω ν (g+σ) (t+s) := by
    intro g
    by_cases hm : t∈completed Ω ν g
    · have hn := completed_additive hΩ hz hm hs
      simp [occupancy,hm,hn]
    · simpa [occupancy,hm] using occupancy_nonneg (Ω := Ω) (ν := ν) (g+σ) (t+s)
  have hp := Equiv.sum_comp (Equiv.addRight σ) (fun g => occupancy Ω ν g (t+s))
  change (∑ g : Q, occupancy Ω ν (g+σ) (t+s)) = ∑ g : Q, occupancy Ω ν g (t+s) at hp
  unfold density
  apply div_le_div_of_nonneg_right _ (le_of_lt (card_pos' (Q := Q)))
  calc (∑ g : Q, occupancy Ω ν g t) ≤ ∑ g : Q, occupancy Ω ν (g+σ) (t+s) :=
      Finset.sum_le_sum (fun g _ => hrow g)
    _ = _ := hp


/-- Translating any slice by an actual anchor cannot reduce its mass. -/
theorem slice_completed_anchor (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs : s∈completed Ω ν σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x ≤
      prefixMass (completed Ω ν) (y+s) - prefixMass (completed Ω ν) (x+s) := by
  rw [slice_integral hΩ,slice_integral hΩ]
  rw [← intervalIntegral.integral_comp_add_right]
  have hi : IntervalIntegrable (fun t => density Ω ν (t+s)) volume x y := by
    simpa using (density_integrable hΩ (x+s) (y+s)).comp_add_right s
  exact intervalIntegral.integral_mono hxy (density_integrable hΩ x y) hi
    (fun t => density_completed_anchor hΩ hz hs t)

theorem slice_anchor (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs : s∈Ω σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x ≤
      prefixMass (completed Ω ν) (y+s) - prefixMass (completed Ω ν) (x+s) :=
  slice_completed_anchor hΩ hz (completed_contains hΩ σ hs) hxy

/-- The `window_monotone` row for the actual window and any real cutoffs. -/
theorem window_monotone (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs : s∈Ω σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (x-s) ≤
      prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (y-s) := by
  have hh := slice_anchor hΩ hz hs (x := x-s) (y := y-s) (by linarith)
  simp only [sub_add_cancel] at hh
  linarith

/-- In particular every positive integer multiple of the chosen root yields a
valid window-monotonicity row, with its actual label. -/
theorem multiple_window_monotone (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (n : ℕ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (x-n*a) ≤
      prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (y-n*a) :=
  window_monotone hΩ hz (CoreJiaRootGeometry.multiple_mem ⟨hΩ.origin,hΩ.additive,hΩ.avoids⟩ ha n) hxy

end Shortcut.W8LOW.WL.CoreJiaRootWindows

