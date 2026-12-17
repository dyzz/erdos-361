module
public import Erdos361Final.BetaReturnReflection

@[expose] public section


/-! Actual anchor translations and window monotonicity.  The mass function in
these statements is computed from the Borel completion of the original model. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.ReturnWindows
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.Final.ReturnCompletion Erdos361.Final.ReturnReflection
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {nu : Q}

theorem intervalMass_eq_zero_of_subset_finite {A : Set ℝ} {a : ℝ}
    (he : A ∩ Icc 0 a ⊆ {0,a}) : intervalMass A a=0 := by
  unfold intervalMass
  have hz : volume (A ∩ Icc 0 a)=0 := measure_mono_null he
    (((Set.finite_singleton a).insert 0).measure_zero volume)
  simp [hz]

theorem multiple_mem (hΩ : TargetAdmissible Ω nu) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (n : ℕ) : n*a∈Ω (n • σ) := by
  induction n with
  | zero => simpa using hΩ.origin
  | succ n ih =>
    simpa [Nat.cast_add,Nat.cast_one,add_mul,succ_nsmul] using
      hΩ.additive (n • σ) σ (n*a) a ih ha

theorem occupancy_nonneg (g : Q) (t : ℝ) : 0 ≤ occupancy Ω nu g t := by
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) t




theorem density_negative (hΩ : TargetAdmissible Ω nu) {t : ℝ} (ht : t<0) : density Ω nu t=0 := by
  have hh : ∀ g : Q, occupancy Ω nu g t=0 := by
    intro g
    have hn : t ∉ completed Ω nu g := fun h => (not_le_of_gt ht) (completed_nonnegative hΩ h)
    simp [occupancy,hn]
  simp [density,hh]

theorem mass_nonpos {t : ℝ} (ht : t≤0) : prefixMass (completed Ω nu) t=0 := by
  simp [prefixMass,intervalMass_nonpos _ ht]

/-- Integral representation including negative arguments, where the actual
prefix and its integral both vanish. -/
theorem mass_integral_all (hΩ : TargetAdmissible Ω nu) (t : ℝ) :
    prefixMass (completed Ω nu) t = ∫ x in 0..t, density Ω nu x := by
  by_cases ht : 0≤t
  · exact mass_integral hΩ ht
  have ht' : t≤0 := le_of_not_ge ht
  rw [mass_nonpos ht']
  have hh : (∫ x in 0..t, density Ω nu x) = ∫ _x in 0..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    intro hi
    rw [Set.uIoc_of_ge ht'] at hi
    exact density_negative hΩ (lt_of_le_of_ne hi.2 hx)
  simpa using hh.symm

theorem slice_integral (hΩ : TargetAdmissible Ω nu) (x y : ℝ) :
    prefixMass (completed Ω nu) y - prefixMass (completed Ω nu) x =
      ∫ t in x..y, density Ω nu t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hΩ 0 x) (density_integrable hΩ x y)
  rw [mass_integral_all hΩ,mass_integral_all hΩ]
  linarith

theorem mass_le_half (hΩ : TargetAdmissible Ω nu) {t : ℝ} (ht : t≤1) :
    prefixMass (completed Ω nu) t ≤ 1/2 := by
  calc prefixMass (completed Ω nu) t ≤ prefixMass (completed Ω nu) 1 :=
      prefixMass_mono _ ht
    _ = 1/2 := mass_one hΩ

theorem mass_at_minimum (hΩ : TargetAdmissible Ω nu) {a : ℝ} (ha : a≤1/2)
    (hmin : ∀ g t, t∈Ω g → 0<t → a≤t) : prefixMass (completed Ω nu) a=0 := by
  rw [completed_mass hΩ ha]
  unfold prefixMass
  have he : ∀ g : Q, intervalMass (Ω g) a=0 := by
    intro g
    apply intervalMass_eq_zero_of_subset_finite
    intro t ht
    by_cases ht0 : t=0
    · simp [ht0]
    · have hb := hmin g t ht.1 (lt_of_le_of_ne ht.2.1 (Ne.symm ht0))
      have htA : t=a := le_antisymm ht.2.2 hb
      simp [htA]
  simp [he]

theorem density_completed_anchor (hΩ : TargetAdmissible Ω nu)
    {s : ℝ} {σ : Q}
    (hs : s∈completed Ω nu σ) (t : ℝ) : density Ω nu t ≤ density Ω nu (t+s) := by
  classical
  have hrow : ∀ g : Q, occupancy Ω nu g t ≤ occupancy Ω nu (g+σ) (t+s) := by
    intro g
    by_cases hm : t∈completed Ω nu g
    · have hn := completed_additive hΩ hm hs
      simp [occupancy,hm,hn]
    · simpa [occupancy,hm] using occupancy_nonneg (Ω := Ω) (nu := nu) (g+σ) (t+s)
  have hp := Equiv.sum_comp (Equiv.addRight σ) (fun g => occupancy Ω nu g (t+s))
  change (∑ g : Q, occupancy Ω nu (g+σ) (t+s)) = ∑ g : Q, occupancy Ω nu g (t+s) at hp
  unfold density
  apply div_le_div_of_nonneg_right _ (le_of_lt (card_pos' (Q := Q)))
  calc (∑ g : Q, occupancy Ω nu g t) ≤ ∑ g : Q, occupancy Ω nu (g+σ) (t+s) :=
      Finset.sum_le_sum (fun g _ => hrow g)
    _ = _ := hp


/-- Translating any slice by an actual anchor cannot reduce its mass. -/
theorem slice_completed_anchor (hΩ : TargetAdmissible Ω nu)
    {s : ℝ} {σ : Q}
    (hs : s∈completed Ω nu σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω nu) y - prefixMass (completed Ω nu) x ≤
      prefixMass (completed Ω nu) (y+s) - prefixMass (completed Ω nu) (x+s) := by
  rw [slice_integral hΩ,slice_integral hΩ]
  rw [← intervalIntegral.integral_comp_add_right]
  have hi : IntervalIntegrable (fun t => density Ω nu (t+s)) volume x y := by
    simpa using (density_integrable hΩ (x+s) (y+s)).comp_add_right s
  exact intervalIntegral.integral_mono hxy (density_integrable hΩ x y) hi
    (fun t => density_completed_anchor hΩ hs t)

theorem slice_anchor (hΩ : TargetAdmissible Ω nu)
    {s : ℝ} {σ : Q}
    (hs : s∈Ω σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω nu) y - prefixMass (completed Ω nu) x ≤
      prefixMass (completed Ω nu) (y+s) - prefixMass (completed Ω nu) (x+s) :=
  slice_completed_anchor hΩ (completed_contains hΩ σ hs) hxy

/-- The `window_monotone` row for the actual window and any real cutoffs. -/
theorem window_monotone (hΩ : TargetAdmissible Ω nu)
    {s : ℝ} {σ : Q}
    (hs : s∈Ω σ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω nu) x - prefixMass (completed Ω nu) (x-s) ≤
      prefixMass (completed Ω nu) y - prefixMass (completed Ω nu) (y-s) := by
  have hh := slice_anchor hΩ hs (x := x-s) (y := y-s) (by linarith)
  simp only [sub_add_cancel] at hh
  linarith

/-- In particular every positive integer multiple of the chosen root yields a
valid window-monotonicity row, with its actual label. -/
theorem multiple_window_monotone (hΩ : TargetAdmissible Ω nu)
    {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (n : ℕ) {x y : ℝ} (hxy : x≤y) :
    prefixMass (completed Ω nu) x - prefixMass (completed Ω nu) (x-n*a) ≤
      prefixMass (completed Ω nu) y - prefixMass (completed Ω nu) (y-n*a) :=
  window_monotone hΩ (multiple_mem hΩ ha n) hxy

end Erdos361.Final.ReturnWindows
