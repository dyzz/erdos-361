module
public import W0Lean.CertificateGroups.C16
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_79_280 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (351/8191:ℝ)<a) (hhi : a<(79/560:ℝ))
    : G (79/280:ℝ)≤(1/20:ℝ) := by
  by_cases hc0 : a≤(2/45:ℝ)
  · exact expanded_257d49e475490371 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(11/240:ℝ)
  · exact expanded_75b165bc38c380f9 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(7/150:ℝ)
  · exact expanded_80831bf577d5a84b p (not_le.mp hc1).le hc2
  by_cases hc3 : a≤(41/840:ℝ)
  · exact expanded_e49e00a6ab210411 p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(1/20:ℝ)
  · exact expanded_912d5d867560f424 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(8/145:ℝ)
  · exact expanded_da807326d3fa4ea8 p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(1/18:ℝ)
  · exact expanded_56c76d9153d123ea p (le_trans (by norm_num) (not_le.mp hc5).le) hc6
  by_cases hc7 : a≤(97/1680:ℝ)
  · exact expanded_d04938586f08a356 p (not_le.mp hc6).le hc7
  by_cases hc8 : a≤(1/15:ℝ)
  · exact expanded_852ab2a86c6a9e6e p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(79/1120:ℝ)
  · exact expanded_cbd8794a9cc86f48 p (not_le.mp hc8).le hc9
  by_cases hc10 : a≤(3/40:ℝ)
  · exact expanded_97eb5d4979277404 p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(23/280:ℝ)
  · exact expanded_a0fac8cef5cce288 p (le_trans (by norm_num) (not_le.mp hc10).le) hc11
  by_cases hc12 : a≤(1/12:ℝ)
  · exact expanded_9aa70fb0ac6a93be p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(13/150:ℝ)
  · exact expanded_c44f125082bb3328 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(4/45:ℝ)
  · exact expanded_96c974fc9bf13cb9 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(51/560:ℝ)
  · exact expanded_c0418d976e81177b p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(11/120:ℝ)
  · exact expanded_91d0df0f138edc9f p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(79/840:ℝ)
  · exact expanded_cd8e948b62c0c145 p (le_trans (by norm_num) (not_le.mp hc16).le) hc17
  by_cases hc18 : a≤(1/10:ℝ)
  · exact expanded_38e9f1418a0b72db p (not_le.mp hc17).le hc18
  by_cases hc19 : a≤(11/100:ℝ)
  · exact expanded_18a65cfcb9e10090 p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(1/9:ℝ)
  · exact expanded_c888ac6efe5364a1 p (le_trans (by norm_num) (not_le.mp hc19).le) hc20
  by_cases hc21 : a≤(97/840:ℝ)
  · exact expanded_9892e10123f808f3 p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(7/60:ℝ)
  · exact expanded_dfcda68dcdb0bf7c p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(33/280:ℝ)
  · exact expanded_9580118ba68006dc p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(3/25:ℝ)
  · exact expanded_776b29bf3643a017 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(103/840:ℝ)
  · exact expanded_b1ed23bd1a88c881 p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(37/300:ℝ)
  · exact expanded_ab986c39340b9df0 p (le_trans (by norm_num) (not_le.mp hc25).le) hc26
  by_cases hc27 : a≤(13/105:ℝ)
  · exact expanded_c707f41c4d11503d p (le_trans (by norm_num) (not_le.mp hc26).le) hc27
  by_cases hc28 : a≤(152231/1220280:ℝ)
  · exact expanded_d28a0382f3471ba2 p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(1/8:ℝ)
  · exact expanded_e301bc24da26a163 p (le_trans (by norm_num) (not_le.mp hc28).le) hc29
  by_cases hc30 : a≤(151/1200:ℝ)
  · exact expanded_1a7e30f94430942b p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(37/280:ℝ)
  · exact expanded_50c6f43416dd5204 p (le_trans (by norm_num) (not_le.mp hc30).le) hc31
  by_cases hc32 : a≤(2/15:ℝ)
  · exact expanded_05d8d3b10d964510 p (le_trans (by norm_num) (not_le.mp hc31).le) hc32
  exact expanded_13b6c8a4925ef0ed p (le_trans (by norm_num) (not_le.mp hc32).le) hhi.le

theorem corner_79_280 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (79/280:ℝ)≤(1/20:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(351/8191:ℝ)
    · exact small_corner_79_280 hΩ ha hroot hmin hs
    by_cases hl : (79/560:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (79/280:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_79_280] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_79_280 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_79_280] using no_positive_w0 hΩ hne (79/280:ℝ)
#print axioms corner_79_280

end Erdos361.W0CertifiedCorners
