module
public import W0Lean.CertificateGroups.C12
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_5_36 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (539/15623:ℝ)<a) (hhi : a<(5/72:ℝ))
    : G (5/36:ℝ)≤(1/72:ℝ) := by
  by_cases hc0 : a≤(5/144:ℝ)
  · exact expanded_891e8d05087a7188 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(13/360:ℝ)
  · exact expanded_bb24db46d9defb18 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(4/99:ℝ)
  · exact expanded_e9776f3a58041ce5 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(2/45:ℝ)
  · exact expanded_78f7a06bb293ce8a p (le_trans (by norm_num) (not_le.mp hc2).le) hc3
  by_cases hc4 : a≤(11/240:ℝ)
  · exact expanded_765e3fa287f4a321 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(5/108:ℝ)
  · exact expanded_afcc8ab6c1916b41 p (le_trans (by norm_num) (not_le.mp hc4).le) hc5
  by_cases hc6 : a≤(1/20:ℝ)
  · exact expanded_ca9caccad3ac83dc p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(1/18:ℝ)
  · exact expanded_bf987b7e94e3ba46 p (not_le.mp hc6).le hc7
  by_cases hc8 : a≤(4/63:ℝ)
  · exact expanded_37e400388beb4a97 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(23/360:ℝ)
  · exact expanded_69df41a508f51bd8 p (le_trans (by norm_num) (not_le.mp hc8).le) hc9
  by_cases hc10 : a≤(9/140:ℝ)
  · exact expanded_8a39514e12e19ab7 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(1/15:ℝ)
  · exact expanded_994ac547c0088c02 p (not_le.mp hc10).le hc11
  exact expanded_8a001c47e3440377 p (not_le.mp hc11).le hhi.le

theorem corner_5_36 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (5/36:ℝ)≤(1/72:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(539/15623:ℝ)
    · exact small_corner_5_36 hΩ ha hroot hmin hs
    by_cases hl : (5/72:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (5/36:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_5_36] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_5_36 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_5_36] using no_positive_w0 hΩ hne (5/36:ℝ)
#print axioms corner_5_36

end Erdos361.W0CertifiedCorners
