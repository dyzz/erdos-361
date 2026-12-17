module
public import W0Lean.CertificateGroups.C04
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_9_136 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (12375/518159:ℝ)<a) (hhi : a<(9/272:ℝ))
    : G (9/136:ℝ)≤(1/272:ℝ) := by
  by_cases hc0 : a≤(1/40:ℝ)
  · exact expanded_fe33adcc790516c4 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(2/75:ℝ)
  · exact expanded_ecce12b823b014f6 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(31/1088:ℝ)
  · exact expanded_dc56b20caa596eab p (not_le.mp hc1).le hc2
  exact expanded_7d9a131b16f7ded6 p (le_trans (by norm_num) (not_le.mp hc2).le) (le_trans hhi.le (by norm_num))

theorem corner_9_136 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (9/136:ℝ)≤(1/272:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(12375/518159:ℝ)
    · exact small_corner_9_136 hΩ ha hroot hmin hs
    by_cases hl : (9/272:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (9/136:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_9_136] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_9_136 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_9_136] using no_positive_w0 hΩ hne (9/136:ℝ)
#print axioms corner_9_136

end Erdos361.W0CertifiedCorners
