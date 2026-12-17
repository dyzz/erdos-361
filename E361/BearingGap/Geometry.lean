module
public import BearingGap.Profile
public import ZeroFibre.ModelPayment
public import W0Lean.MeasuredFibers

@[expose] public section


/-! The large-root overlap interface is discharged for actual fibers. -/
noncomputable section
open Set MeasureTheory
namespace Erdos361.BearingGap
open Erdos361.ZeroFibre Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

theorem positive_slice_point (hΩ : TargetAdmissible Ω nu) {l u : ℝ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (hpos : prefixMass Ω l < prefixMass Ω u) :
    ∃ g t, t ∈ Ω g ∧ l < t ∧ t < u := by
  by_contra hn
  have he : (∫ t in l..u, density Ω t) = 0 := by
    have hh : (∫ t in l..u, density Ω t) = ∫ _t in l..u, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hlu
      intro t ht
      exact density_zero (fun g hg => hn ⟨g,t,hg,ht.1,ht.2⟩)
    simpa using hh
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable (fun g => (hΩ.closed g).measurableSet) 0 l)
    (density_integrable (fun g => (hΩ.closed g).measurableSet) l u)
  rw [integral_eq_prefix (fun g => (hΩ.closed g).measurableSet) hl,
    integral_eq_prefix (fun g => (hΩ.closed g).measurableSet) (hl.trans hlu),he] at hi
  linarith

theorem bearing_point_overlap (hΩ : TargetAdmissible Ω nu) {t : ℝ} {q : Q}
    (hpoint : t ∈ Ω q) (ht : 3/8 < t) (htD : t ≤ D) :
    1/48 < 1/12-(prefixMass Ω (1/3)-prefixMass Ω (1/4)) := by
  let r : ℝ := 2/3-t
  have hr0 : 0 ≤ r := by dsimp [r]; norm_num [D] at htD; linarith
  have hlr : 1/4 ≤ r := by dsimp [r]; norm_num [D] at htD; linarith
  have hrr : r ≤ 1/3 := by dsimp [r]; linarith
  have hp := pair_integral_bound (fun g => (hΩ.closed g).measurableSet) hrr (nu-q) (by
    intro x _ g hx hy
    have hh := hΩ.additive g (nu-q-g) x (r+1/3-x) hx hy
    have hwhole := hΩ.additive (nu-q) q (r+1/3) t (by simpa using hh) hpoint
    have he : r+1/3+t = 1 := by dsimp [r]; ring
    rw [he] at hwhole
    exact hΩ.avoids (by simpa using hwhole))
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable (fun g => (hΩ.closed g).measurableSet) 0 r)
    (density_integrable (fun g => (hΩ.closed g).measurableSet) r (1/3))
  rw [integral_eq_prefix (fun g => (hΩ.closed g).measurableSet) hr0,
    integral_eq_prefix (fun g => (hΩ.closed g).measurableSet) (by norm_num : (0:ℝ)≤1/3)] at hi
  have hlip := prefixMass_lipschitz Ω hlr
  dsimp [r] at hp hlip hi
  linarith


end Erdos361.BearingGap
