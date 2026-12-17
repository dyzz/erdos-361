module
public import LocalPayment.Quotient
public import LocalPayment.Gamma3
public import LocalPayment.Gamma5
public import LocalPayment.Gamma8

@[expose] public section


/-! All finite abelian groups and all target labels. Zero-time labels are
quotiented out with exact normalized mass preservation; no W0 theorem is used. -/
noncomputable section
namespace Erdos361.LocalStability
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.LocalQuotient
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {nu : Q}

theorem gamma3_all_models (hΩ : TargetAdmissible Ω nu)
    (hh : hole Ω (1/4) (1/3)≤1/156) :
    prefixMass Ω (23/60)≤1/12-hole Ω (1/4) (1/3)/2 := by
  have hq := quotient_admissible hΩ
  have hz := fun g hg => (quotient_zero_iff hΩ g).mp hg
  have hs : hole (quotientFiber hΩ) (1/4) (1/3)≤1/156 := by
    simpa only [hole,band,quotient_mass] using hh
  have hb := gamma3_payment hq hz hs
  simpa only [hole,band,quotient_mass] using hb

theorem gamma5_all_models (hΩ : TargetAdmissible Ω nu)
    (hh : hole Ω (1/6) (1/5)≤1/1230) :
    prefixMass Ω (23/60)≤1/12-(hole Ω (1/6) (1/5)+hole Ω (1/3) (23/60))/2 := by
  have hq := quotient_admissible hΩ
  have hz := fun g hg => (quotient_zero_iff hΩ g).mp hg
  have hs : hole (quotientFiber hΩ) (1/6) (1/5)≤1/1230 := by
    simpa only [hole,band,quotient_mass] using hh
  have hb := gamma5_payment hq hz hs
  simpa only [hole,band,quotient_mass] using hb

theorem gamma8_all_models (hΩ : TargetAdmissible Ω nu)
    (hh : hole Ω (1/9) (1/8)≤1/5544) :
    prefixMass Ω (23/60)≤1/12-
      (hole Ω (1/9) (1/8)+hole Ω (2/9) (1/4)+hole Ω (1/3) (3/8))/2 := by
  have hq := quotient_admissible hΩ
  have hz := fun g hg => (quotient_zero_iff hΩ g).mp hg
  have hs : hole (quotientFiber hΩ) (1/9) (1/8)≤1/5544 := by
    simpa only [hole,band,quotient_mass] using hh
  have hb := gamma8_payment hq hz hs
  simpa only [hole,band,quotient_mass] using hb

/-- The formerly open local three-template bridge, now proved for every actual model. -/
theorem local_payment (hΩ : TargetAdmissible Ω nu) : Erdos361.BearingGap.LocalPayment Ω := by
  intro hnot
  by_cases h3 : hole Ω (1/4) (1/3)≤1/156
  · have hh := gamma3_all_models hΩ h3
    have hn := hole_nonneg (Ω := Ω) (by norm_num : (1/4:ℝ)≤1/3)
    change prefixMass Ω (23/60)≤1/12
    linarith
  by_cases h5 : hole Ω (1/6) (1/5)≤1/1230
  · have hh := gamma5_all_models hΩ h5
    have hn1 := hole_nonneg (Ω := Ω) (by norm_num : (1/6:ℝ)≤1/5)
    have hn2 := hole_nonneg (Ω := Ω) (by norm_num : (1/3:ℝ)≤23/60)
    change prefixMass Ω (23/60)≤1/12
    linarith
  by_cases h8 : hole Ω (1/9) (1/8)≤1/5544
  · have hh := gamma8_all_models hΩ h8
    have hn1 := hole_nonneg (Ω := Ω) (by norm_num : (1/9:ℝ)≤1/8)
    have hn2 := hole_nonneg (Ω := Ω) (by norm_num : (2/9:ℝ)≤1/4)
    have hn3 := hole_nonneg (Ω := Ω) (by norm_num : (1/3:ℝ)≤3/8)
    change prefixMass Ω (23/60)≤1/12
    linarith
  apply False.elim
  apply hnot
  constructor
  · unfold hole band at h3
    linarith
  · unfold hole band at h5
    linarith
  · unfold hole band at h8
    linarith


end Erdos361.LocalStability
