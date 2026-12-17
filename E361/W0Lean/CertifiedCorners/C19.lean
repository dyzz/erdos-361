module
public import W0Lean.CertificateGroups.C19
public import W0Lean.CornerReduction

@[expose] public section

noncomputable section
open Set
namespace Erdos361.W0CertifiedCorners
open Erdos361.W0Contract Erdos361.W0CertificateProfile Erdos361.W0ModelCertificates
open Erdos361.W0Model Erdos361.W0SmallRange Erdos361.W0AllCorners Erdos361.W0CornerReduction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem profile_corner_23_60_mask0 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (71/2171:ℝ)<a) (hhi : a<(23/120:ℝ))
    (hb0 : G (1/3:ℝ) = G (23/60:ℝ))
    : G (23/60:ℝ)≤(1/12:ℝ) := by
  by_cases hc0 : a≤(1/20:ℝ)
  · exact expanded_5c309246ee86e59d p (le_trans (by norm_num) hlo.le) hc0 hb0
  by_cases hc1 : a≤(1/16:ℝ)
  · exact expanded_0c54c5db574aa930 p (not_le.mp hc0).le hc1 hb0
  by_cases hc2 : a≤(1/12:ℝ)
  · exact expanded_ccd278ccdd0f324a p (not_le.mp hc1).le hc2 hb0
  by_cases hc3 : a≤(1/10:ℝ)
  · exact expanded_bc75b9bcead5231b p (not_le.mp hc2).le hc3 hb0
  by_cases hc4 : a≤(1/8:ℝ)
  · exact expanded_710264bc29e66ed4 p (not_le.mp hc3).le hc4 hb0
  by_cases hc5 : a≤(13/80:ℝ)
  · exact expanded_7ce754bd2fb8c444 p (not_le.mp hc4).le hc5 hb0
  by_cases hc6 : a≤(1/6:ℝ)
  · exact expanded_15d393877c927c43 p (le_trans (by norm_num) (not_le.mp hc5).le) hc6 hb0
  by_cases hc7 : a≤(7/40:ℝ)
  · exact expanded_6fb5fb4a76e5fd46 p (not_le.mp hc6).le hc7 hb0
  exact expanded_669b6a13241400c5 p (not_le.mp hc7).le hhi.le hb0
theorem profile_corner_23_60_mask1 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (71/2171:ℝ)<a) (hhi : a<(23/120:ℝ))
    (hb0 : G (1/3:ℝ) < G (23/60:ℝ))
    : G (23/60:ℝ)≤(1/12:ℝ) := by
  by_cases hc0 : a≤(1/30:ℝ)
  · exact expanded_adbbcff8a978df84 p (le_trans (by norm_num) hlo.le) hc0 hb0
  by_cases hc1 : a≤(3/80:ℝ)
  · exact expanded_976b626dd83dc618 p (not_le.mp hc0).le hc1 hb0
  by_cases hc2 : a≤(1/24:ℝ)
  · exact expanded_9a039609e9aba79f p (not_le.mp hc1).le hc2 hb0
  by_cases hc3 : a≤(11/240:ℝ)
  · exact expanded_8475adbfce238cc1 p (not_le.mp hc2).le hc3 hb0
  by_cases hc4 : a≤(1/20:ℝ)
  · exact expanded_16c6e66ca27f5082 p (not_le.mp hc3).le hc4 hb0
  by_cases hc5 : a≤(13/240:ℝ)
  · exact expanded_23cdcdad89fa0cee p (not_le.mp hc4).le hc5 hb0
  by_cases hc6 : a≤(7/120:ℝ)
  · exact expanded_2bd7d28abbaefe06 p (not_le.mp hc5).le hc6 hb0
  by_cases hc7 : a≤(29/480:ℝ)
  · exact expanded_490ab77224040a8a p (not_le.mp hc6).le hc7 hb0
  by_cases hc8 : a≤(1/16:ℝ)
  · exact expanded_dd29389ddb6b5bff p (not_le.mp hc7).le hc8 hb0
  by_cases hc9 : a≤(1/15:ℝ)
  · exact expanded_0cbe54891d141f88 p (not_le.mp hc8).le hc9 hb0
  by_cases hc10 : a≤(17/240:ℝ)
  · exact expanded_4f975d3db1ae8fde p (not_le.mp hc9).le hc10 hb0
  by_cases hc11 : a≤(3/40:ℝ)
  · exact expanded_337dd894f58abfda p (not_le.mp hc10).le hc11 hb0
  by_cases hc12 : a≤(1/12:ℝ)
  · exact expanded_69ea459dd7fc874b p (not_le.mp hc11).le hc12 hb0
  by_cases hc13 : a≤(7/80:ℝ)
  · exact expanded_e4b4f093c436616a p (not_le.mp hc12).le hc13 hb0
  by_cases hc14 : a≤(11/120:ℝ)
  · exact expanded_7f1316763fea7304 p (not_le.mp hc13).le hc14 hb0
  by_cases hc15 : a≤(1/10:ℝ)
  · exact expanded_d4143a05ebd56c8e p (not_le.mp hc14).le hc15 hb0
  by_cases hc16 : a≤(13/120:ℝ)
  · exact expanded_558f345457668581 p (not_le.mp hc15).le hc16 hb0
  by_cases hc17 : a≤(1/9:ℝ)
  · exact expanded_3a38c4226642c1fc p (not_le.mp hc16).le hc17 hb0
  by_cases hc18 : a≤(67/600:ℝ)
  · exact expanded_5ab315c57feeb0ba p (le_trans (by norm_num) (not_le.mp hc17).le) hc18 hb0
  by_cases hc19 : a≤(9/80:ℝ)
  · exact expanded_90392bd71a50ae69 p (le_trans (by norm_num) (not_le.mp hc18).le) hc19 hb0
  by_cases hc20 : a≤(7/60:ℝ)
  · exact expanded_eee6429e02a9250f p (not_le.mp hc19).le hc20 hb0
  by_cases hc21 : a≤(1/8:ℝ)
  · exact expanded_0ef877df595def8b p (not_le.mp hc20).le hc21 hb0
  by_cases hc22 : a≤(3/20:ℝ)
  · exact expanded_f40fb1f86f7cf3b1 p (not_le.mp hc21).le hc22 hb0
  by_cases hc23 : a≤(13/80:ℝ)
  · exact expanded_a087bcc5833392ca p (not_le.mp hc22).le hc23 hb0
  by_cases hc24 : a≤(33/200:ℝ)
  · exact expanded_ac1d230998fdb9e3 p (not_le.mp hc23).le hc24 hb0
  by_cases hc25 : a≤(1/6:ℝ)
  · exact expanded_21c567e98ac6ab44 p (not_le.mp hc24).le hc25 hb0
  by_cases hc26 : a≤(7/40:ℝ)
  · exact expanded_63f5d315f94e0952 p (not_le.mp hc25).le hc26 hb0
  exact expanded_ef3e25fdfa59f3bb p (not_le.mp hc26).le hhi.le hb0
theorem profile_corner_23_60 {a : ℝ} {G : ℝ → ℝ} (p : Profile a G)
    (hlo : (71/2171:ℝ)<a) (hhi : a<(23/120:ℝ)) : G (23/60:ℝ)≤(1/12:ℝ) := by
  have hs0 : G (1/3:ℝ)<G (23/60:ℝ) ∨ G (1/3:ℝ)=G (23/60:ℝ) :=
    lt_or_eq_of_le (sub_nonpos.mp (p.mono (1/3:ℝ) (23/60:ℝ) (by norm_num)))
  rcases hs0 with hb0 | hb0
  ·
    exact profile_corner_23_60_mask1 p hlo hhi hb0
  ·
    exact profile_corner_23_60_mask0 p hlo hhi hb0

theorem corner_23_60 {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} (hΩ : Admissible Ω) : prefixMass Ω (23/60:ℝ)≤(1/12:ℝ) := by
  by_cases hne : ∃ g t, t∈Ω g ∧ 0<t
  · obtain ⟨a,ha,⟨σ,hroot⟩,hmin⟩ := exists_minimum hΩ hne
    by_cases hs : a≤(71/2171:ℝ)
    · exact small_corner_23_60 hΩ ha hroot hmin hs
    by_cases hl : (23/120:ℝ)≤a
    · have hh := single_band_all hΩ ha hroot hmin (d := (23/60:ℝ))
        (by norm_num) (by norm_num) (by linarith)
      simpa only [envelope_23_60] using hh
    apply model_bound hΩ ha hroot (by linarith) hmin (by norm_num)
    exact fun G p => profile_corner_23_60 p (lt_of_not_ge hs) (lt_of_not_ge hl)
  · simpa only [envelope_23_60] using no_positive_w0 hΩ hne (23/60:ℝ)
#print axioms corner_23_60

end Erdos361.W0CertifiedCorners
