module
public import W0Lean.CertificateGroups.C11
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_11_90 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (944/28439:ℝ)<a) (hhi : a<(11/180:ℝ))
    : G (11/90:ℝ)≤(1/90:ℝ) := by
  by_cases hc0 : a≤(1/30:ℝ)
  · exact expanded_ffe9fa3268bf1138 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(31/810:ℝ)
  · exact expanded_1742599d437da7d2 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(7/180:ℝ)
  · exact expanded_ee5aff962bfe44a1 p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(1/24:ℝ)
  · exact expanded_ecb647c582a914cb p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(2/45:ℝ)
  · exact expanded_c6606ed9712784d2 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(16/315:ℝ)
  · exact expanded_163de9e03963ce9c p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/130:ℝ)
  · exact expanded_6e555f8248659898 p (le_trans (by norm_num) (not_le.mp hc5).le) hc6
  by_cases hc7 : a≤(1/18:ℝ)
  · exact expanded_1c062e2fe4a0dec5 p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  exact expanded_86330ecf178a9dfd p (not_le.mp hc7).le hhi.le

theorem corner_11_90 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (11/90:ℝ)≤(1/90:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(944/28439:ℝ)
    · exact small_corner_11_90 hΩ ha hroot hmin hs
    by_cases hl : (11/180:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (11/90:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_11_90] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_11_90 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_11_90] using no_positive_w0 hΩ hne (11/90:ℝ)
#print axioms corner_11_90

end Erdos361.W0CertifiedCorners
