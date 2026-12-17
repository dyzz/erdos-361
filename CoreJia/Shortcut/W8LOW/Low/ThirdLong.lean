module
public import Shortcut.W8LOW.Low.Window
public import Shortcut.W8LOW.Low.Slope
public import Shortcut.W8LOW.Low.Fields2

@[expose] public section


/-! # W8LOW: lem:cj-third-long (class level)

`F(v) = μ(Ω;v)` (`prefixMass`), first clock `(a,σ)`, target `ν = μ + μ`.
* `vol_refl`: `t ↦ c - t` preserves Lebesgue measure;
* `refl_bound`: for `1/4 ≤ d ≤ 1/2`, `F(d) ≤ max(d - 1/4, 1/4 - a)` (the reflection `t ↦ 1/2 - t`,
  `g ↦ μ - g`: a point and its reflected partner would give `1/2 ∈ Ω_μ`, so `1 ∈ Ω_ν`);
* `F_lip`: `F(t) ≤ F(s) + (t - s)` for `0 ≤ s ≤ t`;
* `mass_two`: `I·F(d) ≤ r_H(d)(d - s) + r_H(s)(s - a)` for `a ≤ s ≤ d` (`r_H(t)` = classes met by `A(t)`);
* `third_long`: in `73/252 ≤ d < 1/3`, if every `ν`-avoiding `σ`-subgroup has index `≥ 7` and
  `F(d) > βd` with `β ≥ 12/67`, `βd ≥ d - 1/4`, then `a < d/2` (i.e. `x < 1/2`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0Contract

theorem vol_refl (A : Set ℝ) (c : ℝ) : volume ((fun t => c - t) ⁻¹' A) = volume A := by
  have : (fun t : ℝ => c - t) = (fun t => t + c) ∘ (fun t => -t) := by ext; simp; ring
  rw [this, preimage_comp, Measure.measure_preimage_neg, measure_preimage_add_right]

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a : ℝ}


/-- a label and its reflected partner share at most the length of `I = [1/2-d, d]` -/
theorem pair_le (hΩ : TargetAdmissible Ω ν) {μ : Q} (hμ : ν = μ + μ) {d : ℝ} (hd : 1 / 4 ≤ d) (g : Q) :
    (volume (Ω g ∩ Icc (1 / 2 - d) d)).toReal + (volume (Ω (μ - g) ∩ Icc (1 / 2 - d) d)).toReal ≤
      2 * d - 1 / 2 := by
  set I := Icc (1 / 2 - d) d
  set B := (fun t : ℝ => 1 / 2 - t) ⁻¹' (Ω (μ - g) ∩ I)
  have hBI : B ⊆ I := by
    intro t ht
    simp only [B, I, mem_preimage, mem_inter_iff, mem_Icc] at ht ⊢
    constructor <;> linarith [ht.2.1, ht.2.2]
  have hdisj : Disjoint (Ω g ∩ I) B := by
    rw [Set.disjoint_left]
    intro t ht htB
    have h1 := hΩ.additive g (μ - g) t (1 / 2 - t) ht.1 htB.1
    simp only [add_sub_cancel, show t + (1 / 2 - t) = 1 / 2 by ring] at h1
    have h2 := hΩ.additive μ μ (1 / 2) (1 / 2) h1 h1
    rw [← hμ, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h2
    exact hΩ.avoids h2
  have hBm : MeasurableSet B :=
    ((hΩ.closed _).measurableSet.inter measurableSet_Icc).preimage (by fun_prop)
  have hvB : volume B = volume (Ω (μ - g) ∩ I) := vol_refl _ _
  have hI : volume I = ENNReal.ofReal (2 * d - 1 / 2) := by
    simp only [I, Real.volume_Icc]; congr 1; ring
  have hU : volume (Ω g ∩ I) + volume B ≤ volume I := by
    rw [← measure_union hdisj hBm]
    exact measure_mono (union_subset inter_subset_right hBI)
  have hfin1 : volume (Ω g ∩ I) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right (by rw [hI]; simp)
  have hfinB : volume B ≠ ⊤ := measure_ne_top_of_subset hBI (by rw [hI]; simp)
  rw [← hvB, ← ENNReal.toReal_add hfin1 hfinB]
  have := ENNReal.toReal_mono (by rw [hI]; simp) hU
  rw [hI, ENNReal.toReal_ofReal (by linarith)] at this
  exact this

/-- **reflection bound**: `F(d) ≤ max(d - 1/4, 1/4 - a)` for `1/4 ≤ d` -/
theorem refl_bound (hΩ : TargetAdmissible Ω ν) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    {μ : Q} (hμ : ν = μ + μ) {d : ℝ} (hd : 1 / 4 ≤ d) :
    prefixMass Ω d ≤ max (d - 1 / 4) (1 / 4 - a) := by
  set I := Icc (1 / 2 - d) d
  set c := max (1 / 2 - d - a) 0
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hfinI : ∀ g, volume (Ω g ∩ I) ≠ ⊤ := fun g =>
    measure_ne_top_of_subset inter_subset_right (by simp [I, Real.volume_Icc])
  -- per label
  have hper : ∀ g, intervalMass (Ω g) d ≤ c + (volume (Ω g ∩ I)).toReal := by
    intro g
    unfold intervalMass
    have hsub : Ω g ∩ Icc 0 d ⊆ ({0} ∪ Ico a (1 / 2 - d)) ∪ (Ω g ∩ I) := by
      rintro x ⟨hx, hx0, hxd⟩
      rcases hx0.lt_or_eq with hpos | rfl
      · by_cases hlt : x < 1 / 2 - d
        · exact Or.inl (Or.inr ⟨hleast g x hx hpos, hlt⟩)
        · exact Or.inr ⟨hx, by push Not at hlt; exact hlt, hxd⟩
      · exact Or.inl (Or.inl rfl)
    have hA : volume ({0} ∪ Ico a (1 / 2 - d)) ≤ ENNReal.ofReal (1 / 2 - d - a) :=
      (measure_union_le _ _).trans (by simp [Real.volume_Ico])
    have hT : volume (Ω g ∩ Icc 0 d) ≤ ENNReal.ofReal (1 / 2 - d - a) + volume (Ω g ∩ I) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left hA _))
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfinI g⟩) hT
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (hfinI g), ENNReal.toReal_ofReal'] at this
  have hsum1 : ∑ g, intervalMass (Ω g) d ≤ Fintype.card Q * c + ∑ g, (volume (Ω g ∩ I)).toReal := by
    calc ∑ g, intervalMass (Ω g) d ≤ ∑ g, (c + (volume (Ω g ∩ I)).toReal) := Finset.sum_le_sum fun g _ => hper g
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hre : ∑ g, (volume (Ω (μ - g) ∩ I)).toReal = ∑ g, (volume (Ω g ∩ I)).toReal :=
    Fintype.sum_equiv (Equiv.subLeft μ) _ _ (fun g => rfl)
  have hsum2 : 2 * ∑ g, (volume (Ω g ∩ I)).toReal ≤ Fintype.card Q * (2 * d - 1 / 2) := by
    calc 2 * ∑ g, (volume (Ω g ∩ I)).toReal
        = ∑ g, ((volume (Ω g ∩ I)).toReal + (volume (Ω (μ - g) ∩ I)).toReal) := by
          rw [Finset.sum_add_distrib, hre]; ring
      _ ≤ ∑ _g : Q, (2 * d - 1 / 2) := Finset.sum_le_sum fun g _ => pair_le hΩ hμ hd g
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  unfold prefixMass
  rw [div_le_iff₀ hQ]
  have hc : c + (d - 1 / 4) = max (d - 1 / 4) (1 / 4 - a) := by
    simp only [c]
    rcases le_total (1 / 2 - d - a) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [← hc]
  nlinarith

/-- `F` is 1-Lipschitz: `F(t) ≤ F(s) + (t - s)` for `0 ≤ s ≤ t` -/
theorem F_lip (s t : ℝ) (hst : s ≤ t) : prefixMass Ω t ≤ prefixMass Ω s + (t - s) := by
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hper : ∀ g, intervalMass (Ω g) t ≤ intervalMass (Ω g) s + (t - s) := by
    intro g
    unfold intervalMass
    have hsub : Ω g ∩ Icc 0 t ⊆ (Ω g ∩ Icc 0 s) ∪ Ioc s t := by
      rintro x ⟨hx, hx0, hxt⟩
      by_cases hxs : x ≤ s
      · exact Or.inl ⟨hx, hx0, hxs⟩
      · exact Or.inr ⟨by push Not at hxs; exact hxs, hxt⟩
    have hfin : volume (Ω g ∩ Icc 0 s) ≠ ⊤ :=
      measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Icc])
    have hT : volume (Ω g ∩ Icc 0 t) ≤ volume (Ω g ∩ Icc 0 s) + ENNReal.ofReal (t - s) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [Real.volume_Ioc]))
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hT
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at this
  unfold prefixMass
  rw [div_add' _ _ _ hQ.ne', div_le_div_iff_of_pos_right hQ]
  calc ∑ g, intervalMass (Ω g) t ≤ ∑ g, (intervalMass (Ω g) s + (t - s)) :=
        Finset.sum_le_sum fun g _ => hper g
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

theorem not_cls_gt (hΩ : TargetAdmissible Ω ν) {H : AddSubgroup Q} {y : Q ⧸ H} {t : ℝ}
    (hy : y ∉ cls Ω t H) : ∀ g ∈ lab H y, ∀ x ∈ Ω g, t < x := by
  intro g hg x hx
  by_contra hle; push Not at hle
  apply hy
  unfold cls img
  exact Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, hΩ.nonnegative g x hx, hle⟩,
    mem_lab.1 hg⟩

theorem cls_mono {H : AddSubgroup Q} {s t : ℝ} (hst : s ≤ t) : cls Ω s H ⊆ cls Ω t H := by
  intro y hy
  unfold cls img at hy ⊢
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨x, hx, hx0, hxs⟩ := (Finset.mem_filter.1 hg).2
  exact Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, hx0, hxs.trans hst⟩, rfl⟩

/-- two-time mass bound: `I·F(d) ≤ r(d)(d-s) + r(s)(s-a)` -/
theorem mass_two (hΩ : TargetAdmissible Ω ν) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    (H : AddSubgroup Q) {s d : ℝ} (has : a ≤ s) (hsd : s ≤ d) :
    (H.index : ℝ) * prefixMass Ω d ≤
      (cls Ω d H).card * (d - s) + (cls Ω s H).card * (s - a) := by
  rw [← sum_sc_eq H d, Finset.mul_sum]
  have hpt : ∀ y : Q ⧸ H, (H.index : ℝ) * sc Ω H y d ≤
      (if y ∈ cls Ω d H then d - s else 0) + (if y ∈ cls Ω s H then s - a else 0) := by
    intro y
    by_cases hs : y ∈ cls Ω s H
    · have hd : y ∈ cls Ω d H := cls_mono hsd hs
      have := classarea_i_a hleast H y d
      rw [if_pos hd, if_pos hs, max_eq_right (by linarith)] at *
      linarith
    · rw [if_neg hs, add_zero]
      by_cases hd : y ∈ cls Ω d H
      · rw [if_pos hd]
        have := classarea_i (Ω := Ω) H y (v := d) (b := s)
          (fun g hg x hx _ _ => (not_cls_gt hΩ hs g hg x hx).le)
        rwa [max_eq_right (by linarith)] at this
      · rw [if_neg hd]
        have := classarea_i (Ω := Ω) H y (v := d) (b := d)
          (fun g hg x hx _ _ => (not_cls_gt hΩ hd g hg x hx).le)
        rwa [sub_self, max_self] at this
  refine (Finset.sum_le_sum fun y _ => hpt y).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

/-- **lem:cj-third-long** (class level): `x = a/d < 1/2`, for `1/4 ≤ d < 1/3`, any `b < F(d)` with
`b ≥ 3/56` and `b ≥ d - 1/4` (the paper uses `b = bound(X)`, `U_7` and `U_3`). -/
theorem third_long (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) {μ : Q} (hμ : ν = μ + μ)
    (hidx : ∀ J : AddSubgroup Q, σ ∈ J → ν ∉ J → 7 ≤ J.index)
    {d b : ℝ} (had : a ≤ d) (hd1 : 1 / 4 ≤ d) (hd3 : d < 1 / 3) (hb1 : 3 / 56 ≤ b)
    (hb2 : d - 1 / 4 ≤ b) (hY : b < prefixMass Ω d) : a < d / 2 := by
  by_contra hx
  push Not at hx
  set s := min d (1 + a - 3 * d) with hsdef
  have hsd : s ≤ d := min_le_left _ _
  have has : a ≤ s := le_min had (by linarith)
  have hs3 : s ≤ 1 + a - 3 * d := min_le_right _ _
  by_cases hw : 1 < (3 : ℕ) * wq Ω a d + (1 : ℕ) * wq Ω a s
  · obtain ⟨H, hσH, hνH, hcard⟩ := window_pair hΩ ha hσ (m := 3) (n := 1) (t := d) (s := s)
      (by linarith) (by linarith) (by push_cast; linarith) hw
    have hI7 : (7 : ℝ) ≤ H.index := by exact_mod_cast hidx H hσH hνH
    have hm := mass_two hΩ hleast H has hsd
    have hcl : ((cls Ω s H).card : ℝ) ≤ (cls Ω d H).card := by
      exact_mod_cast Finset.card_le_card (cls_mono hsd)
    have hc' : 3 * (cls Ω d H).card + (cls Ω s H).card + 2 ≤ H.index + 4 := by omega
    have hc : 3 * ((cls Ω d H).card : ℝ) + (cls Ω s H).card + 2 ≤ H.index + 4 := by exact_mod_cast hc'
    set R : ℝ := ((cls Ω d H).card : ℝ)
    set S : ℝ := ((cls Ω s H).card : ℝ)
    set I : ℝ := (H.index : ℝ)
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    set M := 7 * b / 9
    have h1 : d - s ≤ 3 * M := by
      rcases min_choice d (1 + a - 3 * d) with h | h
      · rw [← hsdef] at h; rw [h]; simp only [M]; linarith
      · rw [← hsdef] at h; rw [h]; simp only [M]; linarith
    have h2 : d - a ≤ 4 * M := by simp only [M]; nlinarith
    have hRS : R * (d - s) + S * (s - a) ≤ (I + 2) * M := by
      have e : R * (d - s) + S * (s - a) = (R - S) * (d - s) + S * (d - a) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hcl)
      have := mul_le_mul_of_nonneg_left h2 hS0
      have hM : 0 ≤ M := by simp only [M]; linarith
      nlinarith
    have hIY : I * prefixMass Ω d ≤ I * b := by
      have hM : 0 ≤ M := by simp only [M]; linarith
      have : (I + 2) * M ≤ I * b := by simp only [M]; nlinarith
      linarith
    have hI0 : 0 < I := by linarith
    have := le_of_mul_le_mul_left hIY hI0
    linarith
  · push Not at hw
    push_cast at hw
    have hz1 := (field_zero hΩ ha hleast (v := d - a) (by linarith)).2
    have hz2 := (field_zero hΩ ha hleast (v := s - a) (by linarith)).2
    have e1 := aw_eq hΩ ha d
    have e2 := aw_eq hΩ ha s
    rw [hz1, sub_zero] at e1
    rw [hz2, sub_zero] at e2
    have h3 : 3 * prefixMass Ω d + prefixMass Ω s ≤ a := by
      have := mul_le_mul_of_nonneg_left hw ha.le
      nlinarith
    have hlip := F_lip (Ω := Ω) s d hsd
    rcases min_choice d (1 + a - 3 * d) with h | h
    · rw [← hsdef] at h
      rw [h] at h3
      have hr := refl_bound hΩ hleast hμ (d := d) (by linarith)
      have : prefixMass Ω d ≤ 1 / 4 - a := by
        rcases le_total (d - 1 / 4) (1 / 4 - a) with h' | h'
        · rwa [max_eq_right h'] at hr
        · rw [max_eq_left h'] at hr; linarith
      nlinarith
    · rw [← hsdef] at h
      rw [h] at hlip h3
      linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.third_long
