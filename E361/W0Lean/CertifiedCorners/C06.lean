module
public import W0Lean.CertificateGroups.C06
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_8_105 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (6929/264809:ℝ)<a) (hhi : a<(4/105:ℝ))
    : G (8/105:ℝ)≤(1/210:ℝ) := by
  by_cases hc0 : a≤(31/1050:ℝ)
  · exact expanded_69b1ddedf9a32ce1 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(1/30:ℝ)
  · exact expanded_1fac89414beb9234 p (le_trans (by norm_num) (not_le.mp hc0).le) hc1
  by_cases hc2 : a≤(31/840:ℝ)
  · exact expanded_d5c34839e2ea5c5c p (not_le.mp hc1).le hc2
  exact expanded_748e648005596dcd p (not_le.mp hc2).le hhi.le

theorem corner_8_105 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (8/105:ℝ)≤(1/210:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(6929/264809:ℝ)
    · exact small_corner_8_105 hΩ ha hroot hmin hs
    by_cases hl : (4/105:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (8/105:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_8_105] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_8_105 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_8_105] using no_positive_w0 hΩ hne (8/105:ℝ)
#print axioms corner_8_105

end Erdos361.W0CertifiedCorners
