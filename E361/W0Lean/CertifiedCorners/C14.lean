module
public import W0Lean.CertificateGroups.C14
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_4_21 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (125/3569:ℝ)<a) (hhi : a<(2/21:ℝ))
    : G (4/21:ℝ)≤(1/42:ℝ) := by
  by_cases hc0 : a≤(31/840:ℝ)
  · exact expanded_910df719750dd941 p (le_trans (by norm_num) hlo.le) hc0
  by_cases hc1 : a≤(3/74:ℝ)
  · exact expanded_f5a3680b2925b54b p (not_le.mp hc0).le hc1
  by_cases hc2 : a≤(1/24:ℝ)
  · exact expanded_97e3554732b11ae9 p (le_trans (by norm_num) (not_le.mp hc1).le) hc2
  by_cases hc3 : a≤(3/64:ℝ)
  · exact expanded_2d8cb25b7f137842 p (not_le.mp hc2).le hc3
  by_cases hc4 : a≤(1/21:ℝ)
  · exact expanded_f6e2ef1c292eee9b p (le_trans (by norm_num) (not_le.mp hc3).le) hc4
  by_cases hc5 : a≤(1/20:ℝ)
  · exact expanded_8fdcaed3f87d5ee3 p (not_le.mp hc4).le hc5
  by_cases hc6 : a≤(8/147:ℝ)
  · exact expanded_7f6644de806d1ed1 p (not_le.mp hc5).le hc6
  by_cases hc7 : a≤(16/273:ℝ)
  · exact expanded_a6d3caddadac70fb p (le_trans (by norm_num) (not_le.mp hc6).le) hc7
  by_cases hc8 : a≤(32/525:ℝ)
  · exact expanded_d5576886e92c2aab p (le_trans (by norm_num) (not_le.mp hc7).le) hc8
  by_cases hc9 : a≤(11/180:ℝ)
  · exact expanded_4efe27138d2c5eb4 p (le_trans (by norm_num) (not_le.mp hc8).le) hc9
  by_cases hc10 : a≤(13/210:ℝ)
  · exact expanded_c86506e578c18727 p (le_trans (by norm_num) (not_le.mp hc9).le) hc10
  by_cases hc11 : a≤(4/63:ℝ)
  · exact expanded_7a7749ae3875543d p (not_le.mp hc10).le hc11
  by_cases hc12 : a≤(1/15:ℝ)
  · exact expanded_83bd5e82379363c9 p (not_le.mp hc11).le hc12
  by_cases hc13 : a≤(8/105:ℝ)
  · exact expanded_60480d5dfb060c3e p (not_le.mp hc12).le hc13
  by_cases hc14 : a≤(7/90:ℝ)
  · exact expanded_955cfcd7dd3c9fa3 p (not_le.mp hc13).le hc14
  by_cases hc15 : a≤(19/240:ℝ)
  · exact expanded_1a4173e42e8e037e p (not_le.mp hc14).le hc15
  by_cases hc16 : a≤(67/840:ℝ)
  · exact expanded_e4088b2ea9d5088c p (le_trans (by norm_num) (not_le.mp hc15).le) hc16
  by_cases hc17 : a≤(29/360:ℝ)
  · exact expanded_8496180c49fb1e32 p (not_le.mp hc16).le hc17
  by_cases hc18 : a≤(317/3906:ℝ)
  · exact expanded_e3d76f95b7a42e25 p (not_le.mp hc17).le hc18
  by_cases hc19 : a≤(13/160:ℝ)
  · exact expanded_bd21e7331adda623 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19
  by_cases hc20 : a≤(49/600:ℝ)
  · exact expanded_96dcd315de65de1f p (not_le.mp hc19).le hc20
  by_cases hc21 : a≤(59/720:ℝ)
  · exact expanded_bdcf92c1c9649aeb p (not_le.mp hc20).le hc21
  by_cases hc22 : a≤(23/280:ℝ)
  · exact expanded_20911ca93dd9bdda p (not_le.mp hc21).le hc22
  by_cases hc23 : a≤(33/400:ℝ)
  · exact expanded_f86044819e5c0498 p (not_le.mp hc22).le hc23
  by_cases hc24 : a≤(1/12:ℝ)
  · exact expanded_97a31240b9008f0f p (not_le.mp hc23).le hc24
  by_cases hc25 : a≤(80581/927612:ℝ)
  · exact expanded_6426dfa091f0a50d p (not_le.mp hc24).le hc25
  by_cases hc26 : a≤(73/840:ℝ)
  · exact expanded_d4b4a0c8a8baf34a p (le_trans (by norm_num) (not_le.mp hc25).le) hc26
  by_cases hc27 : a≤(7/80:ℝ)
  · exact expanded_f0e9f86980822a93 p (not_le.mp hc26).le hc27
  by_cases hc28 : a≤(37/420:ℝ)
  · exact expanded_551c1c9592f662f0 p (not_le.mp hc27).le hc28
  by_cases hc29 : a≤(4/45:ℝ)
  · exact expanded_6d28b44783236af1 p (not_le.mp hc28).le hc29
  by_cases hc30 : a≤(19/210:ℝ)
  · exact expanded_37f5b028b5d9dd58 p (not_le.mp hc29).le hc30
  exact expanded_a4afcd33006c3e4e p (not_le.mp hc30).le hhi.le

theorem corner_4_21 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (4/21:ℝ)≤(1/42:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(125/3569:ℝ)
    · exact small_corner_4_21 hΩ ha hroot hmin hs
    by_cases hl : (2/21:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (4/21:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_4_21] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_4_21 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_4_21] using no_positive_w0 hΩ hne (4/21:ℝ)
#print axioms corner_4_21

end Erdos361.W0CertifiedCorners
