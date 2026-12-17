module
public import W0Lean.CertificateGroups.C03
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_19_306 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (16064/702575:ℝ)<a) (hhi : a<(19/612:ℝ))
    : G (19/306:ℝ)≤(1/306:ℝ) := by
  by_cases hc0 : a≤(1/40:ℝ)
  · exact expanded_4a0963cc9cfdf765 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(31/1071:ℝ)
  · exact expanded_7e9e46643043229b p (not_le.mp hc0).le hc1
  exact expanded_1b3dc3adc5727e41 p (le_trans (by norm_num) (not_le.mp hc1).le) (le_trans hhi.le (by norm_num))

theorem corner_19_306 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (19/306:ℝ)≤(1/306:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(16064/702575:ℝ)
    · exact small_corner_19_306 hΩ ha hroot hmin hs
    by_cases hl : (19/612:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (19/306:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_19_306] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_19_306 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_19_306] using no_positive_w0 hΩ hne (19/306:ℝ)
#print axioms corner_19_306

end Erdos361.W0CertifiedCorners
