module
public import W0Lean.CertificateGroups.C13
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_9_56 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (279/7895:ℝ)<a) (hhi : a<(9/112:ℝ))
    : G (9/56:ℝ)≤(1/56:ℝ) := by
  by_cases hc0 : a≤(9/224:ℝ)
  · exact expanded_02419e30a9da1782 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(1/24:ℝ)
  · exact expanded_0e30c385d9ac142a p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(2/45:ℝ)
  · exact expanded_8e6b82373bdccc02 p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(79/1680:ℝ)
  · exact expanded_e0e61e4e8f67df69 p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(4/77:ℝ)
  · exact expanded_5f01e81fe5c182b3 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(3/56:ℝ)
  · exact expanded_7e37d6e9271954f9 p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(1/18:ℝ)
  · exact expanded_27e67751392ce88b p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(4/63:ℝ)
  · exact expanded_1add0b76127486af p (not_le.mp hc6).le hc7
  by_cases hc8 : a≤(1/15:ℝ)
  · exact expanded_918fc0b715deccfd p (le_trans (by norm_num) (not_le.mp hc7).le) hc8
  by_cases hc9 : a≤(1/14:ℝ)
  · exact expanded_7a70b1af28f5067c p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(43/600:ℝ)
  · exact expanded_b748a03bb68dfd4e p (le_trans (by norm_num) (not_le.mp hc9).le) hc10
  by_cases hc11 : a≤(23/320:ℝ)
  · exact expanded_6e80578f152d5643 p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(121/1680:ℝ)
  · exact expanded_9b798d5785b75714 p (le_trans (by norm_num) (not_le.mp hc11).le) hc12
  by_cases hc13 : a≤(13/180:ℝ)
  · exact expanded_24acf603de62aebd p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(61/840:ℝ)
  · exact expanded_44ab5a9772889b22 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(11/150:ℝ)
  · exact expanded_2627faaacc902dce p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(3/40:ℝ)
  · exact expanded_2874fc6eb1562074 p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(13/168:ℝ)
  · exact expanded_8e0a959460e26b60 p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(7/90:ℝ)
  · exact expanded_01b85a273452b2d6 p (not_le.mp hc17).le hc18
  exact expanded_6617c78b324aeae6 p (not_le.mp hc18).le hhi.le

theorem corner_9_56 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (9/56:ℝ)≤(1/56:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(279/7895:ℝ)
    · exact small_corner_9_56 hΩ ha hroot hmin hs
    by_cases hl : (9/112:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (9/56:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_9_56] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_9_56 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_9_56] using no_positive_w0 hΩ hne (9/56:ℝ)
#print axioms corner_9_56

end Erdos361.W0CertifiedCorners
