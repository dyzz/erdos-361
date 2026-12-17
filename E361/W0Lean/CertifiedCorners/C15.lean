module
public import W0Lean.CertificateGroups.C15
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_7_30 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (44/1379:ℝ)<a) (hhi : a<(7/60:ℝ))
    : G (7/30:ℝ)≤(1/30:ℝ) := by
  by_cases hc0 : a≤(1/30:ℝ)
  · exact expanded_402596b5141c2db9 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(31/810:ℝ)
  · exact expanded_2fdb3c654d18ddd6 p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(7/180:ℝ)
  · exact expanded_0dbd52f3cf418d6a p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(1/25:ℝ)
  · exact expanded_a827ad777ffbde67 p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(1/24:ℝ)
  · exact expanded_063df9963a801232 p (not_le.mp hc3).le hc4
  by_cases hc5 : a≤(11/240:ℝ)
  · exact expanded_29095c6c3ff0c790 p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(7/150:ℝ)
  · exact expanded_7b2c6ae305b45af3 p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(1/20:ℝ)
  · exact expanded_ee35c369668a309e p (not_le.mp hc6).le hc7
  by_cases hc8 : a≤(21/380:ℝ)
  · exact expanded_a4175c84879565e7 p (not_le.mp hc7).le hc8
  by_cases hc9 : a≤(1/18:ℝ)
  · exact expanded_eeaf505d7c1c5ebd p (le_trans (by norm_num) (not_le.mp hc8).le) hc9
  by_cases hc10 : a≤(17/300:ℝ)
  · exact expanded_9db1ed40146f4d6b p (not_le.mp hc9).le hc10
  by_cases hc11 : a≤(7/120:ℝ)
  · exact expanded_d812679c3525b1fb p (le_trans (by norm_num) (not_le.mp hc10).le) hc11
  by_cases hc12 : a≤(1/15:ℝ)
  · exact expanded_c25006e4d1805cc9 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(16/225:ℝ)
  · exact expanded_8d852e010ef4b283 p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(13/180:ℝ)
  · exact expanded_30b30966e6c15fdd p (le_trans (by norm_num) (not_le.mp hc13).le) hc14
  by_cases hc15 : a≤(7/96:ℝ)
  · exact expanded_d99617072e571f64 p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(79/1080:ℝ)
  · exact expanded_bf8c9e0a3aa25671 p (not_le.mp hc15).le hc16
  by_cases hc17 : a≤(11/150:ℝ)
  · exact expanded_160d493f96931f62 p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(31/420:ℝ)
  · exact expanded_b0dd017ed98b1712 p (not_le.mp hc17).le hc18
  by_cases hc19 : a≤(3/40:ℝ)
  · exact expanded_8ba60a1c51877455 p (not_le.mp hc18).le hc19
  by_cases hc20 : a≤(8/105:ℝ)
  · exact expanded_c0fd4f17299e68df p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(7/90:ℝ)
  · exact expanded_c2cb38ca141a78cb p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(1/12:ℝ)
  · exact expanded_137b0ceef7889165 p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(7/75:ℝ)
  · exact expanded_4af5d8d22d84674c p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(17/180:ℝ)
  · exact expanded_f9de2cbaa6a62b21 p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(2/21:ℝ)
  · exact expanded_210b73f39cca5350 p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(23/240:ℝ)
  · exact expanded_c80ef904d306d189 p (not_le.mp hc25).le hc26
  by_cases hc27 : a≤(31/320:ℝ)
  · exact expanded_e2d3f71b7f43245e p (not_le.mp hc26).le hc27
  by_cases hc28 : a≤(7/72:ℝ)
  · exact expanded_5ea02d16bf1307a1 p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(41/420:ℝ)
  · exact expanded_fb04288ece901655 p (not_le.mp hc28).le hc29
  by_cases hc30 : a≤(47/480:ℝ)
  · exact expanded_05e817da9be666e6 p (not_le.mp hc29).le hc30
  by_cases hc31 : a≤(53/540:ℝ)
  · exact expanded_11aa8c3194824b0a p (not_le.mp hc30).le hc31
  by_cases hc32 : a≤(59/600:ℝ)
  · exact expanded_ae51360d83762c4d p (not_le.mp hc31).le hc32
  by_cases hc33 : a≤(71/720:ℝ)
  · exact expanded_49a7e2accc840a5b p (not_le.mp hc32).le hc33
  by_cases hc34 : a≤(83/840:ℝ)
  · exact expanded_0a799b970705ff32 p (not_le.mp hc33).le hc34
  by_cases hc35 : a≤(19/192:ℝ)
  · exact expanded_0050a842e78dca23 p (not_le.mp hc34).le hc35
  by_cases hc36 : a≤(107/1080:ℝ)
  · exact expanded_8b487e4bab10dd1f p (not_le.mp hc35).le hc36
  by_cases hc37 : a≤(5701/57340:ℝ)
  · exact expanded_434de920ab316976 p (not_le.mp hc36).le hc37
  by_cases hc38 : a≤(191/1920:ℝ)
  · exact expanded_4ca939de57a86f56 p (le_trans (by norm_num) (not_le.mp hc37).le) hc38
  by_cases hc39 : a≤(43/432:ℝ)
  · exact expanded_29aaaaef1a380106 p (not_le.mp hc38).le hc39
  by_cases hc40 : a≤(1/10:ℝ)
  · exact expanded_8ca0a41b14c839eb p (not_le.mp hc39).le hc40
  by_cases hc41 : a≤(73/720:ℝ)
  · exact expanded_527cc94fd63e804b p (not_le.mp hc40).le hc41
  by_cases hc42 : a≤(61/600:ℝ)
  · exact expanded_49d01b2432bc0f9b p (not_le.mp hc41).le hc42
  by_cases hc43 : a≤(49/480:ℝ)
  · exact expanded_7ba5230c72692e6c p (not_le.mp hc42).le hc43
  by_cases hc44 : a≤(37/360:ℝ)
  · exact expanded_a0b3351984b53a00 p (le_trans (by norm_num) (not_le.mp hc43).le) hc44
  by_cases hc45 : a≤(31/300:ℝ)
  · exact expanded_4dce9c8e89ad0f2e p (not_le.mp hc44).le hc45
  by_cases hc46 : a≤(5/48:ℝ)
  · exact expanded_9069ea6bc1f7055d p (not_le.mp hc45).le hc46
  by_cases hc47 : a≤(11/105:ℝ)
  · exact expanded_6aa912e19989a370 p (not_le.mp hc46).le hc47
  by_cases hc48 : a≤(8/75:ℝ)
  · exact expanded_d8effa9a7e01687b p (le_trans (by norm_num) (not_le.mp hc47).le) hc48
  by_cases hc49 : a≤(13/120:ℝ)
  · exact expanded_845f571f72a22b52 p (not_le.mp hc48).le hc49
  by_cases hc50 : a≤(1/9:ℝ)
  · exact expanded_901a9fb81a1af6f8 p (not_le.mp hc49).le hc50
  by_cases hc51 : a≤(17/150:ℝ)
  · exact expanded_ea1a23ba77cfe00f p (not_le.mp hc50).le hc51
  exact expanded_100058e181971d11 p (le_trans (by norm_num) (not_le.mp hc51).le) hhi.le

theorem corner_7_30 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (7/30:ℝ)≤(1/30:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(44/1379:ℝ)
    · exact small_corner_7_30 hΩ ha hroot hmin hs
    by_cases hl : (7/60:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (7/30:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_7_30] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_7_30 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_7_30] using no_positive_w0 hΩ hne (7/30:ℝ)
#print axioms corner_7_30

end Erdos361.W0CertifiedCorners
