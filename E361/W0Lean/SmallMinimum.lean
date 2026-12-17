module
public import W0Lean.TerminalMass
public import W0Lean.QuotientModel

@[expose] public section


/-! The small-minimum estimate used at the 22 corners, from actual model mass. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0SmallMinimum
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0WindowEstimates Erdos361.W0WindowIntegral Erdos361.W0TerminalMass
open Erdos361.W0Model Erdos361.W0QuotientModel
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

private theorem parabola_mono {z u : ℝ} (hzu : z≤u) (hu : u≤1) : z-z^2/2≤u-u^2/2 := by
  have hh := mul_nonneg (sub_nonneg.mpr hzu) (show 0≤2-u-z by linarith)
  nlinarith

/-- Any positive integer k with k*d≤1 is permitted; floor(1/d) is the sharpest
choice in this family. No abstract mass-profile assumptions are left. -/
theorem small_minimum_estimate (hΩ : Admissible Ω)
    (hz : ∀ g : Q,(0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0<d) (hd2 : d≤1/2) (k : ℕ) (hk : 0<k) (hkd : k*d≤1) :
    prefixMass Ω d≤(1-a)*d^2/2+((2*(k:ℝ)-1)*a)/(2*(k:ℝ)^2) := by
  have hI := window_integral_bound hΩ hz ha hroot ha2 hmin hd (by linarith)
  have hT := terminal_mass_bound hΩ ha d
  have hzle := window_le_inv hΩ hz ha hroot hd.le k hk hkd
  have hkreal : (0:ℝ)<k := by exact_mod_cast hk
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hu : 1/(k:ℝ)≤1 := (div_le_one hkreal).mpr hk1
  have hP := mul_le_mul_of_nonneg_left (parabola_mono hzle hu) ha.le
  have he : a*(1/(k:ℝ)-(1/(k:ℝ))^2/2)=((2*(k:ℝ)-1)*a)/(2*(k:ℝ)^2) := by
    field_simp
  rw [he] at hP
  rw [completed_mass hΩ hd2] at hT
  linarith

/-- The same estimate in the original model, after the proved zero-time quotient. -/
theorem small_minimum_all (hΩ : Admissible Ω) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0<d) (hd2 : d≤1/2) (k : ℕ) (hk : 0<k) (hkd : k*d≤1) :
    prefixMass Ω d≤(1-a)*d^2/2+((2*(k:ℝ)-1)*a)/(2*(k:ℝ)^2) := by
  have hq := quotient_admissible hΩ
  have hz : ∀ g,(0:ℝ)∈quotientFiber hΩ g → g=0 :=
    fun g hg => (quotient_zero_iff hΩ g).mp hg
  have hqr : a∈quotientFiber hΩ (QuotientAddGroup.mk' (zeroSubgroup hΩ) σ) := ⟨σ,rfl,hroot⟩
  have hqm : ∀ g t,t∈quotientFiber hΩ g → 0<t → a≤t := by
    rintro g t ⟨q,hq,ht⟩ hpos
    exact hmin q t ht hpos
  have hh := small_minimum_estimate hq hz ha hqr ha2 hqm hd hd2 k hk hkd
  rwa [quotient_mass] at hh

end Erdos361.W0SmallMinimum
