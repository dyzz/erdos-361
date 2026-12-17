module
public import W0Lean.CertificateGroups.C01
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_21_380 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (25839/1227779:ℝ)<a) (hhi : a<(21/760:ℝ))
    : G (21/380:ℝ)≤(1/380:ℝ) := by
  by_cases hc0 : a≤(5/228:ℝ)
  · exact expanded_e27fd37fbd5cc08d p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(31/1140:ℝ)
  · exact expanded_f1ec29653b76752a p (not_le.mp hc0).le hc1
  exact expanded_f7a42e48fde98c75 p (le_trans (by norm_num) (not_le.mp hc1).le) hhi.le

theorem corner_21_380 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (21/380:ℝ)≤(1/380:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(25839/1227779:ℝ)
    · exact small_corner_21_380 hΩ ha hroot hmin hs
    by_cases hl : (21/760:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (21/380:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_21_380] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_21_380 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_21_380] using no_positive_w0 hΩ hne (21/380:ℝ)
#print axioms corner_21_380

end Erdos361.W0CertifiedCorners
