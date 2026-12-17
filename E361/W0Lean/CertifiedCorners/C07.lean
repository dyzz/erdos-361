module
public import W0Lean.CertificateGroups.C07
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_15_182 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (5004/182363:ℝ)<a) (hhi : a<(15/364:ℝ))
    : G (15/182:ℝ)≤(1/182:ℝ) := by
  by_cases hc0 : a≤(5/182:ℝ)
  · exact expanded_5d43d1e8bdb53906 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(1/30:ℝ)
  · exact expanded_d458db79cae37608 p (not_le.mp hc0).le hc1
  exact expanded_b3f17f023fa97950 p (not_le.mp hc1).le (le_trans hhi.le (by norm_num))

theorem corner_15_182 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (15/182:ℝ)≤(1/182:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(5004/182363:ℝ)
    · exact small_corner_15_182 hΩ ha hroot hmin hs
    by_cases hl : (15/364:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (15/182:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_15_182] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_15_182 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_15_182] using no_positive_w0 hΩ hne (15/182:ℝ)
#print axioms corner_15_182

end Erdos361.W0CertifiedCorners
