module
public import W0Lean.CertificateGroups.C09
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_13_132 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (2375/78539:ℝ)<a) (hhi : a<(13/264:ℝ))
    : G (13/132:ℝ)≤(1/132:ℝ) := by
  by_cases hc0 : a≤(1/30:ℝ)
  · exact expanded_b1a7b580a48f15b7 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(31/660:ℝ)
  · exact expanded_04138f5cd6ae1f63 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(17/360:ℝ)
  · exact expanded_a51cd12eb4d165b9 p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(8/165:ℝ)
  · exact expanded_5446a4b21a1866a7 p (not_le.mp hc2).le hc3
  exact expanded_6a33764ebfb399b5 p (le_trans (by norm_num) (not_le.mp hc3).le) hhi.le

theorem corner_13_132 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (13/132:ℝ)≤(1/132:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(2375/78539:ℝ)
    · exact small_corner_13_132 hΩ ha hroot hmin hs
    by_cases hl : (13/264:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (13/132:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_13_132] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_13_132 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_13_132] using no_positive_w0 hΩ hne (13/132:ℝ)
#print axioms corner_13_132

end Erdos361.W0CertifiedCorners
