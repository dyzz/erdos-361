module
public import W0Lean.CertificateGroups.C10
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_6_55 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (1539/48509:ℝ)<a) (hhi : a<(3/55:ℝ))
    : G (6/55:ℝ)≤(1/110:ℝ) := by
  by_cases hc0 : a≤(1/30:ℝ)
  · exact expanded_7d9752ea0904b326 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(31/825:ℝ)
  · exact expanded_d514db90530c3279 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(1/24:ℝ)
  · exact expanded_ea98e93909b5dcef p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(7/165:ℝ)
  · exact expanded_08b4b49c34c7e852 p (le_trans (by norm_num) (not_le.mp hc2).le) hc3
  by_cases hc4 : a≤(1/20:ℝ)
  · exact expanded_f356731549a2d277 p (not_le.mp hc3).le hc4
  exact expanded_fc723d4fefaff35c p (not_le.mp hc4).le hhi.le

theorem corner_6_55 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (6/55:ℝ)≤(1/110:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(1539/48509:ℝ)
    · exact small_corner_6_55 hΩ ha hroot hmin hs
    by_cases hl : (3/55:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (6/55:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_6_55] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_6_55 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_6_55] using no_positive_w0 hΩ hne (6/55:ℝ)
#print axioms corner_6_55

end Erdos361.W0CertifiedCorners
