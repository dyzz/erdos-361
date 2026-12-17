module
public import W0Lean.CertificateGroups.C00
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_11_210 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (32129/1588019:ℝ)<a) (hhi : a<(11/420:ℝ))
    : G (11/210:ℝ)≤(1/420:ℝ) := by
  by_cases hc0 : a≤(31/1260:ℝ)
  · exact expanded_64196d4a20c68f2e p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(1/40:ℝ)
  · exact expanded_d05b406e942df355 p (le_trans (by norm_num) (not_le.mp hc0).le) hc1
  exact expanded_3f726e1f2de38601 p (not_le.mp hc1).le (le_trans hhi.le (by norm_num))

theorem corner_11_210 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (11/210:ℝ)≤(1/420:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(32129/1588019:ℝ)
    · exact small_corner_11_210 hΩ ha hroot hmin hs
    by_cases hl : (11/420:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (11/210:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_11_210] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_11_210 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_11_210] using no_positive_w0 hΩ hne (11/210:ℝ)
#print axioms corner_11_210

end Erdos361.W0CertifiedCorners
