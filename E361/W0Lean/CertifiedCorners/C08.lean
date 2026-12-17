module
public import W0Lean.CertificateGroups.C08
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_7_78 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (3509/121835:ℝ)<a) (hhi : a<(7/156:ℝ))
    : G (7/78:ℝ)≤(1/156:ℝ) := by
  by_cases hc0 : a≤(31/936:ℝ)
  · exact expanded_938ea2c1fe00af14 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(1/30:ℝ)
  · exact expanded_5db42b18610a5f06 p (le_trans (by norm_num) (not_le.mp hc0).le) hc1
  by_cases hc2 : a≤(31/780:ℝ)
  · exact expanded_12b1bd9514813653 p (not_le.mp hc1).le hc2
  exact expanded_a0564013ef1f7f0a p (not_le.mp hc2).le hhi.le

theorem corner_7_78 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (7/78:ℝ)≤(1/156:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(3509/121835:ℝ)
    · exact small_corner_7_78 hΩ ha hroot hmin hs
    by_cases hl : (7/156:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (7/78:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_7_78] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_7_78 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_7_78] using no_positive_w0 hΩ hne (7/78:ℝ)
#print axioms corner_7_78

end Erdos361.W0CertifiedCorners
