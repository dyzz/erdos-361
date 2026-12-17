module
public import W0Lean.CertificateGroups.C05
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_17_240 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (9359/374639:ℝ)<a) (hhi : a<(17/480:ℝ))
    : G (17/240:ℝ)≤(1/240:ℝ) := by
  by_cases hc0 : a≤(1/40:ℝ)
  · exact expanded_26ee476b2bd2afcf p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(31/960:ℝ)
  · exact expanded_9438e74313610cae p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(1/30:ℝ)
  · exact expanded_05e52a3b4ca0a9ae p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(2891/84720:ℝ)
  · exact expanded_123f05031a540fbf p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(41/1200:ℝ)
  · exact expanded_ea1da08ca60b29a0 p (le_trans (by norm_num) (not_le.mp hc3).le) hc4
  by_cases hc5 : a≤(37/1080:ℝ)
  · exact expanded_e0f2e04029a254c4 p (not_le.mp hc4).le hc5
  exact expanded_905e2fabecf6b174 p (not_le.mp hc5).le hhi.le

theorem corner_17_240 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (17/240:ℝ)≤(1/240:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(9359/374639:ℝ)
    · exact small_corner_17_240 hΩ ha hroot hmin hs
    by_cases hl : (17/480:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (17/240:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_17_240] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_17_240 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_17_240] using no_positive_w0 hΩ hne (17/240:ℝ)
#print axioms corner_17_240

end Erdos361.W0CertifiedCorners
