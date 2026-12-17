module
public import Shortcut.W8LOW.Low.Strips
public import Shortcut.W8LOW.Low.Slide

@[expose] public section


/-! # W8LOW: def:cj-d23-classes and lem:cj-d23-classarea (class area) on an arbitrary finite Abelian group

`sc_H(y;v) = (1/|Q|) Σ_{g ∈ y} Leb(Ω_g ∩ [0,v])` (`sc`), `str_H` is `Low.str`; `I = [Q:H]`.
The clock hypothesis of the paper ("`a` is the least positive time") is `hleast`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- `sc_H(y;v)` -/
def sc (Ω : Q → Set ℝ) (H : AddSubgroup Q) (y : Q ⧸ H) (v : ℝ) : ℝ :=
  (∑ g ∈ lab H y, (volume (Ω g ∩ Icc 0 v)).toReal) / Fintype.card Q

theorem index_pos (H : AddSubgroup Q) : (0 : ℝ) < H.index := by
  have : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  exact_mod_cast Nat.pos_of_ne_zero this

theorem card_pos' : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos

/-- class average: `I · (Σ_{g∈y} f g)/|Q| ≤ m` when every `f g ≤ m` -/
theorem index_avg_le (H : AddSubgroup Q) (y : Q ⧸ H) (f : Q → ℝ) (m : ℝ) (h : ∀ g ∈ lab H y, f g ≤ m) :
    (H.index : ℝ) * ((∑ g ∈ lab H y, f g) / Fintype.card Q) ≤ m := by
  have hs : ∑ g ∈ lab H y, f g ≤ (lab H y).card * m := by
    have := Finset.sum_le_sum h; simpa [mul_comm] using this
  have hI := card_lab_mul_index H y
  rw [mul_div_assoc', div_le_iff₀ card_pos', ← hI]
  have := mul_le_mul_of_nonneg_left hs (index_pos H).le
  linarith


theorem vol_Ioc_ne_top {A : Set ℝ} (x y : ℝ) : volume (A ∩ Ioc x y) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)

theorem vol_Icc_ne_top {A : Set ℝ} (x y : ℝ) : volume (A ∩ Icc x y) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)

variable {Ω : Q → Set ℝ} {ν σ : Q} {a : ℝ}

/-- the strip is the increment of the class area: `sc(v) - sc(v-a) = str(v)` -/
theorem sc_sub_sc (hΩ : TargetAdmissible Ω ν) (ha : 0 ≤ a) (H : AddSubgroup Q) (y : Q ⧸ H) (v : ℝ) :
    sc Ω H y v - sc Ω H y (v - a) = str Ω a H y v := by
  unfold sc str
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  unfold win
  have hm := (hΩ.closed g).measurableSet
  rcases le_or_gt 0 (v - a) with h0 | h0
  · have hu : Ω g ∩ Icc 0 v = (Ω g ∩ Icc 0 (v - a)) ∪ (Ω g ∩ Ioc (v - a) v) := by
      rw [← inter_union_distrib_left, Icc_union_Ioc_eq_Icc h0 (by linarith)]
    have hdis : Disjoint (Ω g ∩ Icc 0 (v - a)) (Ω g ∩ Ioc (v - a) v) := by
      rw [Set.disjoint_left]; rintro x ⟨_, _, h1⟩ ⟨_, h2, _⟩; linarith
    rw [hu, measure_union hdis (hm.inter measurableSet_Ioc),
      ENNReal.toReal_add (vol_Icc_ne_top _ _) (vol_Ioc_ne_top _ _)]
    ring
  · have he : Ω g ∩ Icc 0 (v - a) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨_, h1, h2⟩; linarith
    have he2 : Ω g ∩ Icc 0 v = Ω g ∩ Ioc (v - a) v := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨hx, h1, h2⟩; exact ⟨hx, by linarith, h2⟩
      · rintro ⟨hx, h1, h2⟩; exact ⟨hx, hΩ.nonnegative _ _ hx, h2⟩
    rw [he, he2]; simp

/-- **lem:cj-d23-classarea (i)**: if every positive time `≤ v` of the class is `≥ b` (`b ≥ 0`), then
`I·sc(y;v) ≤ max(0, v-b)`. -/
theorem classarea_i (H : AddSubgroup Q) (y : Q ⧸ H) {v b : ℝ}
    (hb : ∀ g ∈ lab H y, ∀ x ∈ Ω g, 0 < x → x ≤ v → b ≤ x) :
    (H.index : ℝ) * sc Ω H y v ≤ max 0 (v - b) := by
  apply index_avg_le
  intro g hg
  have hsub : Ω g ∩ Icc 0 v ⊆ {0} ∪ Icc b v := by
    rintro x ⟨hx, h0, hv⟩
    rcases h0.lt_or_eq with h | h
    · exact Or.inr ⟨hb g hg x hx h hv, hv⟩
    · exact Or.inl h.symm
  have h1 : volume (Ω g ∩ Icc 0 v) ≤ ENNReal.ofReal (v - b) := by
    calc volume (Ω g ∩ Icc 0 v) ≤ volume ({0} ∪ Icc b v) := measure_mono hsub
      _ ≤ volume ({0} : Set ℝ) + volume (Icc b v) := measure_union_le _ _
      _ = ENNReal.ofReal (v - b) := by simp [Real.volume_Icc]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal'] at this
  rw [max_comm]; exact this

/-- (i) with the least positive time `a`. -/
theorem classarea_i_a (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x) (H : AddSubgroup Q) (y : Q ⧸ H) (v : ℝ) :
    (H.index : ℝ) * sc Ω H y v ≤ max 0 (v - a) :=
  classarea_i H y (fun g _ x hx hx0 _ => hleast g x hx hx0)

/-- (i) with `b = 0`. -/
theorem classarea_i_zero (H : AddSubgroup Q) (y : Q ⧸ H) (v : ℝ) :
    (H.index : ℝ) * sc Ω H y v ≤ max 0 v := by
  have := classarea_i (Ω := Ω) (b := 0) H y (v := v) (fun g _ x _ hx0 _ => hx0.le)
  simpa using this

theorem sc_nonneg (H : AddSubgroup Q) (y : Q ⧸ H) (v : ℝ) : 0 ≤ sc Ω H y v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)

theorem str_nonneg (H : AddSubgroup Q) (y : Q ⧸ H) (v : ℝ) : 0 ≤ str Ω a H y v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)

/-- **lem:cj-d23-classarea (ii)**: `I(sc(y;v') - sc(y;v)) ≤ v' - v` for `v ≤ v'`. -/
theorem classarea_ii (hΩ : TargetAdmissible Ω ν) (H : AddSubgroup Q) (y : Q ⧸ H) {v v' : ℝ} (hvv : v ≤ v') :
    (H.index : ℝ) * (sc Ω H y v' - sc Ω H y v) ≤ v' - v := by
  have hd : sc Ω H y v' - sc Ω H y v = sc Ω H y v' - sc Ω H y (v' - (v' - v)) := by ring_nf
  rw [hd, sc_sub_sc hΩ (by linarith) H y v']
  unfold str
  apply index_avg_le
  intro g _
  have h1 : volume (win Ω (v' - v) v' g) ≤ ENNReal.ofReal (v' - (v' - (v' - v))) := by
    rw [← Real.volume_Ioc]; exact measure_mono inter_subset_right
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by linarith)] at this
  linarith

/-- **lem:cj-d23-classarea (iii)** (sliding bound): if `a ≤ y` and `str(c;v) ≤ a/(2I)` on `(0,y]`, then
`I·sc(c;y) ≤ y/2 - a/4`. -/
theorem classarea_iii' (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    (H : AddSubgroup Q) (c : Q ⧸ H) {y : ℝ} (hay : a ≤ y)
    (hs : ∀ v, 0 < v → v ≤ y → str Ω a H c v ≤ a / (2 * H.index)) :
    (H.index : ℝ) * sc Ω H c y ≤ y / 2 - a / 4 := by
  have hI := index_pos H
  apply classarea_iii (fun v => (H.index : ℝ) * sc Ω H c v) ha hay
  · intro v _; exact classarea_i_a hleast H c v
  · intro v hav hvy
    have h1 := sc_sub_sc hΩ ha.le H c v
    have h2 := hs v (by linarith) hvy
    have : (H.index : ℝ) * str Ω a H c v ≤ a / 2 := by
      calc (H.index : ℝ) * str Ω a H c v ≤ H.index * (a / (2 * H.index)) := by gcongr
        _ = a / 2 := by field_simp
    show (H.index : ℝ) * sc Ω H c v - H.index * sc Ω H c (v - a) ≤ a / 2
    rw [← mul_sub, h1]; exact this

/-- **lem:cj-d23-classarea (iv)** (early half strip): if `a ≤ d`, `y ≤ d` and
`2d·def(c) - a/2 < y` (written `2d - 2I·sc(c;d) - a/2 < y`), some `v ∈ (0,y]` has `str(c;v) > a/(2I)`. -/
theorem classarea_iv (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    (H : AddSubgroup Q) (c : Q ⧸ H) {d y : ℝ} (had : a ≤ d) (hyd : y ≤ d)
    (hdef : 2 * d - 2 * (H.index * sc Ω H c d) - a / 2 < y) :
    ∃ v, 0 < v ∧ v ≤ y ∧ a / (2 * H.index) < str Ω a H c v := by
  by_contra hno
  push Not at hno
  have h1 := classarea_i_a hleast H c d
  rw [max_eq_right (by linarith)] at h1
  have hay : a ≤ y := by linarith
  have h3 := classarea_iii' hΩ ha hleast H c hay hno
  have h2 := classarea_ii hΩ H c hyd
  nlinarith

/-- **lem:cj-d23-classarea (v)** (early point): if `0 < s ≤ 1`, `0 ≤ d` and `def(c) < s`
(`d - I·sc(c;d) < s d`), some label of `c` has a time in `(0, sd)`. -/
theorem classarea_v (H : AddSubgroup Q) (c : Q ⧸ H) {d s : ℝ} (hd : 0 ≤ d) (hs1 : s ≤ 1)
    (hdef : d - H.index * sc Ω H c d < s * d) :
    ∃ g ∈ lab H c, ∃ x ∈ Ω g, 0 < x ∧ x < s * d := by
  by_contra hno
  push Not at hno
  have h := classarea_i (Ω := Ω) (b := s * d) H c (v := d)
    (fun g hg x hx hx0 _ => hno g hg x hx hx0)
  have : max 0 (d - s * d) = d - s * d := max_eq_right (by nlinarith)
  rw [this] at h
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.classarea_i
#print axioms Shortcut.W8LOW.Low.classarea_ii
#print axioms Shortcut.W8LOW.Low.classarea_iii'
#print axioms Shortcut.W8LOW.Low.classarea_iv
#print axioms Shortcut.W8LOW.Low.classarea_v
