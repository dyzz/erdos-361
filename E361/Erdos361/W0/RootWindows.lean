module
public import Erdos361.W0.ReflectionMass

@[expose] public section


/-! Actual anchor translations and window monotonicity.  The mass function in
these statements is computed from the Borel completion of the original model. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0RootWindows
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0Model
open Erdos361.W0Completion Erdos361.W0ReflectionMass
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ}

theorem occupancy_nonneg (g : Q) (t : ℝ) : 0 ≤ occupancy Ω g t := by
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) t




theorem density_negative (hΩ : Admissible Ω) {t : ℝ} (ht : t<0) : density Ω t=0 := by
  have hh : ∀ g : Q, occupancy Ω g t=0 := by
    intro g
    have hn : t ∉ completed Ω g := fun h => (not_le_of_gt ht) (completed_nonnegative hΩ h)
    simp [occupancy,hn]
  simp [density,hh]

theorem mass_nonpos {t : ℝ} (ht : t≤0) : prefixMass (completed Ω) t=0 := by
  simp [prefixMass,intervalMass_nonpos _ ht]

/-- Integral representation including negative arguments, where the actual
prefix and its integral both vanish. -/
theorem mass_integral_all (hΩ : Admissible Ω) (t : ℝ) :
    prefixMass (completed Ω) t = ∫ x in 0..t, density Ω x := by
  by_cases ht : 0≤t
  · exact mass_integral hΩ ht
  have ht' : t≤0 := le_of_not_ge ht
  rw [mass_nonpos ht']
  have hh : (∫ x in 0..t, density Ω x) = ∫ _x in 0..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro hi
    rw [Set.uIoc_of_ge ht'] at hi
    exact density_negative hΩ (lt_of_le_of_ne hi.2 hx)
  simpa using hh.symm

theorem slice_integral (hΩ : Admissible Ω) (x y : ℝ) :
    prefixMass (completed Ω) y - prefixMass (completed Ω) x =
      ∫ t in x..y, density Ω t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hΩ 0 x) (density_integrable hΩ x y)
  rw [mass_integral_all hΩ,mass_integral_all hΩ]
  linarith

theorem mass_le_half (hΩ : Admissible Ω) {t : ℝ} (ht : t≤1) :
    prefixMass (completed Ω) t ≤ 1/2 := by
  calc prefixMass (completed Ω) t ≤ prefixMass (completed Ω) 1 :=
      prefixMass_mono _ ht
    _ = 1/2 := mass_one hΩ

theorem mass_at_minimum (hΩ : Admissible Ω) {a : ℝ} (ha : a≤1/2)
    (hmin : ∀ g t, t∈Ω g → 0<t → a≤t) : prefixMass (completed Ω) a=0 := by
  rw [completed_mass hΩ ha]
  exact mass_zero_below_minimum hΩ hmin le_rfl

theorem density_completed_anchor (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs : s∈completed Ω σ) (t : ℝ) : density Ω t ≤ density Ω (t+s) := by
  classical
  have hrow : ∀ g : Q, occupancy Ω g t ≤ occupancy Ω (g+σ) (t+s) := by
    intro g
    by_cases hm : t∈completed Ω g
    · have hn := completed_additive hΩ hz hm hs
      simp [occupancy,hm,hn]
    · simpa [occupancy,hm] using occupancy_nonneg (Ω := Ω) (g+σ) (t+s)
  have hp := Equiv.sum_comp (Equiv.addRight σ) (fun g => occupancy Ω g (t+s))
  change (∑ g : Q, occupancy Ω (g+σ) (t+s)) = ∑ g : Q, occupancy Ω g (t+s) at hp
  unfold density
  apply div_le_div_of_nonneg_right _ (le_of_lt (card_pos' (Q := Q)))
  calc (∑ g : Q, occupancy Ω g t) ≤ ∑ g : Q, occupancy Ω (g+σ) (t+s) :=
      Finset.sum_le_sum (fun g _ => hrow g)
    _ = _ := hp


/-- Translating any slice by an actual anchor cannot reduce its mass. -/
theorem slice_completed_anchor (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs : s∈completed Ω σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω) y - prefixMass (completed Ω) x ≤
      prefixMass (completed Ω) (y+s) - prefixMass (completed Ω) (x+s) := by
  rw [slice_integral hΩ,slice_integral hΩ]
  rw [← intervalIntegral.integral_comp_add_right]
  have hi : IntervalIntegrable (fun t => density Ω (t+s)) volume x y := by
    simpa using (density_integrable hΩ (x+s) (y+s)).comp_add_right s
  exact intervalIntegral.integral_mono hxy (density_integrable hΩ x y) hi
    (fun t => density_completed_anchor hΩ hz hs t)

theorem slice_anchor (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs : s∈Ω σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω) y - prefixMass (completed Ω) x ≤
      prefixMass (completed Ω) (y+s) - prefixMass (completed Ω) (x+s) :=
  slice_completed_anchor hΩ hz (completed_contains hΩ σ hs) hxy

/-- The `window_monotone` row for the actual window and any real cutoffs. -/
theorem window_monotone (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs : s∈Ω σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω) x - prefixMass (completed Ω) (x-s) ≤
      prefixMass (completed Ω) y - prefixMass (completed Ω) (y-s) := by
  have hh := slice_anchor hΩ hz hs (x := x-s) (y := y-s) (by linarith)
  simp only [sub_add_cancel] at hh
  linarith

/-- In particular every positive integer multiple of the chosen root yields a
valid window-monotonicity row, with its actual label. -/
theorem multiple_window_monotone (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (n : ℕ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω) x - prefixMass (completed Ω) (x-n*a) ≤
      prefixMass (completed Ω) y - prefixMass (completed Ω) (y-n*a) :=
  window_monotone hΩ hz (multiple_mem hΩ ha n) hxy

end Erdos361.W0RootWindows
