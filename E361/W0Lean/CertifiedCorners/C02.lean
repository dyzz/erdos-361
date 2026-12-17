module
public import W0Lean.CertificateGroups.C02
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_10_171 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (20519/936053:ℝ)<a) (hhi : a<(5/171:ℝ))
    : G (10/171:ℝ)≤(1/342:ℝ) := by
  by_cases hc0 : a≤(1/45:ℝ)
  · exact expanded_b7c255fe6bb19d8c p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(1/40:ℝ)
  · exact expanded_e60f82670c707d22 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(43/1710:ℝ)
  · exact expanded_c9542dfe94fe4805 p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  exact expanded_476e886924f88653 p (not_le.mp hc2).le (le_trans hhi.le (by norm_num))

theorem corner_10_171 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (10/171:ℝ)≤(1/342:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(20519/936053:ℝ)
    · exact small_corner_10_171 hΩ ha hroot hmin hs
    by_cases hl : (5/171:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (10/171:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_10_171] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_10_171 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_10_171] using no_positive_w0 hΩ hne (10/171:ℝ)
#print axioms corner_10_171

end Erdos361.W0CertifiedCorners
