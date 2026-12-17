module
public import Erdos361Final.Models
public import W0Lean.RootOrbit

@[expose] public section


/-! # W8LOW: lem:cj-d23-classstrips (ii) (complementary class strips) on an arbitrary finite Abelian group

Setting of the lemma: `Ω` is target-admissible on a finite Abelian group `Q` with target `ν`, `a > 0`,
`a ∈ Ω σ`, `H ≤ Q` of index `I` with `σ ∈ H`. For a class `y ∈ Q/H`,
`str(y;v) = (1/|Q|) Σ_{g ∈ y} Leb(Ω_g ∩ (v-a, v])`.

The proof is the paper's: on the circle `𝕋 = ℝ/(na)ℤ` (`n = |Q|`) the clock orbits
`X_t(g) = {x + ja : j < n, x ∈ Ω_{g - jσ} ∩ (t-a,t]}` (E361's `circleOrbit`) of a label `g ∈ c` and of the
complementary label `g' = ν - γ - g ∈ c'` are disjoint after reflection (shift avoidance, winquot (c)), so their
lengths add up to at most `na`; summing over `g ∈ c` gives the bound. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Pointwise

namespace Shortcut.W8LOW.Low

open Erdos361.Final Erdos361.W0RootOrbit Erdos361.W0CircleProjection

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- the window `Ω_g ∩ (v-a, v]` -/
def win (Ω : Q → Set ℝ) (a v : ℝ) (g : Q) : Set ℝ := Ω g ∩ Ioc (v - a) v

open scoped Classical in
/-- the labels of the class `y ∈ Q/H` -/
def lab (H : AddSubgroup Q) (y : Q ⧸ H) : Finset Q := Finset.univ.filter fun g => (g : Q ⧸ H) = y

/-- `str_H(y;v)` -/
def str (Ω : Q → Set ℝ) (a : ℝ) (H : AddSubgroup Q) (y : Q ⧸ H) (v : ℝ) : ℝ :=
  (∑ g ∈ lab H y, (volume (win Ω a v g)).toReal) / Fintype.card Q

theorem mem_lab {H : AddSubgroup Q} {y : Q ⧸ H} {g : Q} : g ∈ lab H y ↔ (g : Q ⧸ H) = y := by
  classical
  simp [lab]

/-- a class has `|H|` labels -/
theorem card_lab (H : AddSubgroup Q) (y : Q ⧸ H) : (lab H y).card = Nat.card H := by
  classical
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hinj : Function.Injective (fun h : H => x + (h : Q)) :=
    fun h1 h2 e => Subtype.ext (add_left_cancel e)
  have : lab H (x : Q ⧸ H) = Finset.univ.image (fun h : H => x + (h : Q)) := by
    ext g
    simp only [mem_lab, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hg
      have hm : -x + g ∈ H := QuotientAddGroup.eq.1 hg.symm
      exact ⟨⟨-x + g, hm⟩, by show x + (-x + g) = g; abel⟩
    · rintro ⟨h, rfl⟩
      exact (QuotientAddGroup.eq.2 (by rw [show -x + (x + (h : Q)) = h by abel]; exact h.2)).symm
  rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]

/-- `|H| · I = |Q|` -/
theorem card_lab_mul_index (H : AddSubgroup Q) (y : Q ⧸ H) :
    ((lab H y).card : ℝ) * H.index = Fintype.card Q := by
  rw [card_lab, ← Nat.card_eq_fintype_card, ← H.index_mul_card]
  push_cast; ring

/-- the label shift by an element of `H` permutes a class -/
theorem sum_lab_sub {H : AddSubgroup Q} (y : Q ⧸ H) {s : Q} (hs : s ∈ H) (f : Q → ℝ) :
    ∑ g ∈ lab H y, f (g - s) = ∑ g ∈ lab H y, f g := by
  apply Finset.sum_nbij' (fun g => g - s) (fun g => g + s)
  · intro g hg
    rw [mem_lab] at hg ⊢
    rw [← hg]; exact (QuotientAddGroup.eq.2 (by rw [show -g + (g - s) = -s by abel]; exact H.neg_mem hs)).symm
  · intro g hg
    rw [mem_lab] at hg ⊢
    rw [← hg]; exact (QuotientAddGroup.eq.2 (by rw [show -g + (g + s) = s by abel]; exact hs)).symm
  · intro g _; simp
  · intro g _; simp
  · intro g _; rfl

/-- the reflection `g ↦ κ - g` maps the class `y` onto `κ̄ - y` -/
theorem sum_lab_refl {H : AddSubgroup Q} (y : Q ⧸ H) (κ : Q) (f : Q → ℝ) :
    ∑ g ∈ lab H y, f (κ - g) = ∑ g ∈ lab H ((κ : Q ⧸ H) - y), f g := by
  apply Finset.sum_nbij' (fun g => κ - g) (fun g => κ - g)
  · intro g hg
    rw [mem_lab] at hg ⊢
    rw [← hg]; rfl
  · intro g hg
    rw [mem_lab] at hg ⊢
    simp [hg]
  · intro g _; simp
  · intro g _; simp
  · intro g _; rfl


/-! ### Clock orbits on the circle -/

section Orbit

variable (Ω : Q → Set ℝ) (a T : ℝ) (σ : Q)

/-- `X_v(g) = {x + ja mod T : j < |Q|, x ∈ Ω_{g - jσ} ∩ (v-a, v]}` -/
def orb (v : ℝ) (g : Q) : Set (AddCircle T) := circleOrbit T (win Ω a v) a σ (Fintype.card Q) g

variable {Ω a T σ}

theorem win_meas {ν : Q} (hΩ : TargetAdmissible Ω ν) (v : ℝ) (g : Q) : MeasurableSet (win Ω a v g) :=
  (hΩ.closed g).measurableSet.inter measurableSet_Ioc

theorem orb_volume [Fact (0 < T)] {ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a)
    (hT : (Fintype.card Q : ℝ) * a = T) (v : ℝ) (g : Q) :
    (volume (orb Ω a T σ v g)).toReal =
      ∑ j ∈ Finset.range (Fintype.card Q), (volume (win Ω a v (g - j • σ))).toReal := by
  have hA : ∀ g, win Ω a v g ⊆ Ioc (v - a) v := fun _ => inter_subset_right
  have h1 : volume (orb Ω a T σ v g) = volume (realOrbit (win Ω a v) a σ (Fintype.card Q) g) := by
    apply projected_volume (realOrbit_measurable (win_meas hΩ v) a σ _ g)
    simpa [hT] using realOrbit_subset ha hA σ (Fintype.card Q) g
  rw [h1, realOrbit_volume ha (win_meas hΩ v) hA, ENNReal.toReal_sum]
  intro j _
  exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono (hA _))

theorem orb_measurable [Fact (0 < T)] {ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a)
    (hT : (Fintype.card Q : ℝ) * a = T) (v : ℝ) (g : Q) : MeasurableSet (orb Ω a T σ v g) :=
  circleOrbit_measurable ha (win_meas hΩ v) (fun _ => inter_subset_right) σ _ hT g

theorem mem_orb {v : ℝ} {g : Q} {z : AddCircle T} (hz : z ∈ orb Ω a T σ v g) :
    ∃ j : ℕ, ∃ x ∈ win Ω a v (g - j • σ), (((x + j * a : ℝ)) : AddCircle T) = z := by
  obtain ⟨r, hr, rfl⟩ := hz
  obtain ⟨j, hr⟩ := mem_iUnion.1 hr
  obtain ⟨_, x, hx, rfl⟩ := mem_iUnion.1 hr
  exact ⟨j, x, hx, rfl⟩

/-- the clock shift `Ω_g + Na ⊆ Ω_{g + Nσ}` -/
theorem clock_shift {ν : Q} (hΩ : TargetAdmissible Ω ν) (hσ : a ∈ Ω σ) {g : Q} {s : ℝ} (hs : s ∈ Ω g) :
    ∀ N : ℕ, s + N * a ∈ Ω (g + N • σ)
  | 0 => by simpa using hs
  | N + 1 => by
    have := hΩ.additive _ _ _ _ (clock_shift hΩ hσ hs N) hσ
    have e1 : s + ((N + 1 : ℕ) : ℝ) * a = s + N * a + a := by push_cast; ring
    have e2 : g + (N + 1) • σ = g + N • σ + σ := by rw [succ_nsmul, add_assoc]
    rw [e1, e2]; exact this

/-- **shift avoidance** (lem:cj-winquot (c) for two summands): the orbit of `g` at `t` and the reflected orbit
of `g' = ν - γ - g` at `u` are disjoint when `t + u + e < 1 + a`, `e ∈ Ω_γ`. -/
theorem orb_avoid [Fact (0 < T)] {ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ)
    (hT : (Fintype.card Q : ℝ) * a = T) {γ g g' : Q} {e t u : ℝ} (he : e ∈ Ω γ) (hg : g + g' + γ = ν)
    (hlt : t + u + e < 1 + a) :
    Disjoint (orb Ω a T σ t g) ((fun z => (((1 - e : ℝ)) : AddCircle T) - z) ⁻¹' orb Ω a T σ u g') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨j, x, ⟨hx, hx1, hx2⟩, hxz⟩ := mem_orb hz
  obtain ⟨j', x', ⟨hx', hx1', hx2'⟩, hxz'⟩ := mem_orb hz'
  dsimp only at hxz'
  have hsum : (((x + j * a + (x' + j' * a)) : ℝ) : AddCircle T) = (((1 - e : ℝ)) : AddCircle T) := by
    rw [AddCircle.coe_add, hxz, hxz']; abel
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hsum)
  rw [zsmul_eq_mul, ← hT] at hk
  set n := Fintype.card Q
  -- the integer clock count `J = j + j' - k n`
  set J : ℤ := j + j' - k * n with hJ
  have hJa : (J : ℝ) * a = 1 - x - x' - e := by
    rw [hJ]; push_cast; linarith
  have hJ0 : 0 ≤ J := by
    by_contra hneg
    have : (J : ℝ) ≤ -1 := by exact_mod_cast (show J ≤ -1 by omega)
    nlinarith
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hJ0
  have hs := hΩ.additive _ _ _ _ (hΩ.additive _ _ _ _ hx hx') he
  have h1 := clock_shift hΩ hσ hs N
  have htime : x + x' + e + N * a = 1 := by
    have : ((N : ℤ) : ℝ) * a = 1 - x - x' - e := by rw [← hN]; exact hJa
    push_cast at this; linarith
  have hlabel : g - j • σ + (g' - j' • σ) + γ + N • σ = ν := by
    have hnσ : n • σ = 0 := card_nsmul_eq_zero
    have hNz : (N : ℤ) = j + j' - k * n := by rw [← hN]
    rw [← hg]
    have h0 : ((N : ℤ) - j - j') • σ = 0 := by
      rw [show (N : ℤ) - j - j' = -k * n by rw [hNz]; ring, mul_zsmul, natCast_zsmul, hnσ, zsmul_zero]
    have : N • σ - j • σ - j' • σ = 0 := by
      rw [sub_zsmul, sub_zsmul] at h0
      simp only [natCast_zsmul] at h0
      rw [← h0]; abel
    calc g - j • σ + (g' - j' • σ) + γ + N • σ = g + g' + γ + (N • σ - j • σ - j' • σ) := by abel
      _ = g + g' + γ := by rw [this, add_zero]
  rw [htime, hlabel] at h1
  exact hΩ.avoids h1

end Orbit

/-- two disjoint measurable sets of the circle have total length at most `T` -/
theorem circle_disjoint_le {T : ℝ} [hT : Fact (0 < T)] {A B : Set (AddCircle T)} (hB : MeasurableSet B)
    (hAB : Disjoint A B) : (volume A).toReal + (volume B).toReal ≤ T := by
  have hu : volume (A ∪ B) ≤ volume (univ : Set (AddCircle T)) := measure_mono (subset_univ _)
  rw [measure_union hAB hB, AddCircle.measure_univ] at hu
  have hfin : volume A + volume B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin le_self_add)
    (ne_top_of_le_ne_top hfin le_add_self)]
  exact (ENNReal.toReal_le_of_le_ofReal hT.out.le hu)

/-- the reflection `z ↦ ξ - z` preserves length on the circle -/
theorem circle_refl_volume {T : ℝ} [Fact (0 < T)] (ξ : AddCircle T) (S : Set (AddCircle T)) :
    volume ((fun z => ξ - z) ⁻¹' S) = volume S := by
  have : (fun z => ξ - z) ⁻¹' S = -((fun z => z + ξ) ⁻¹' S) := by ext z; simp [sub_eq_neg_add, add_comm]
  rw [this, Measure.measure_neg, measure_preimage_add_right]

/-- class sum of an orbit: `Σ_{g ∈ c} |X_v(g - κ)| = n · Σ_{g ∈ c} |Ω_g ∩ (v-a,v]|` for `σ ∈ H` -/
theorem sum_orb_volume {T : ℝ} [Fact (0 < T)] {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν)
    (ha : 0 < a) (hT : (Fintype.card Q : ℝ) * a = T) {H : AddSubgroup Q} (hσH : σ ∈ H) (y : Q ⧸ H)
    (v : ℝ) : ∑ g ∈ lab H y, (volume (orb Ω a T σ v g)).toReal =
      Fintype.card Q * ∑ g ∈ lab H y, (volume (win Ω a v g)).toReal := by
  simp_rw [orb_volume hΩ ha hT]
  rw [Finset.sum_comm]
  have : ∀ j : ℕ, ∑ g ∈ lab H y, (volume (win Ω a v (g - j • σ))).toReal =
      ∑ g ∈ lab H y, (volume (win Ω a v g)).toReal :=
    fun j => sum_lab_sub y (H.nsmul_mem hσH j) (fun g => (volume (win Ω a v g)).toReal)
  simp_rw [this]
  simp

/-- **lem:cj-d23-classstrips (ii)**. `Ω` target-admissible on `Q` with target `ν`, clock `a ∈ Ω_σ`, `a > 0`,
`σ ∈ H`; classes `y, y'` with `ν - γ ∈ y + y'`, `e ∈ Ω_γ`, `t + u + e < 1 + a`. Then
`str(y;t) + str(y';u) ≤ a / [Q:H]`. -/
theorem classstrips_ii {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 < a)
    (hσ : a ∈ Ω σ) {H : AddSubgroup Q} (hσH : σ ∈ H) (y y' : Q ⧸ H) {γ : Q} {e : ℝ} (he : e ∈ Ω γ)
    (hy : ((ν - γ : Q) : Q ⧸ H) = y + y') {t u : ℝ} (hlt : t + u + e < 1 + a) :
    str Ω a H y t + str Ω a H y' u ≤ a / H.index := by
  set n := Fintype.card Q
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  set T : ℝ := n * a
  have : Fact (0 < T) := ⟨mul_pos hn ha⟩
  have hT : (n : ℝ) * a = T := rfl
  set ξ : AddCircle T := (((1 - e : ℝ)) : AddCircle T)
  -- each label of `y` with its complementary label
  have hpair : ∀ g ∈ lab H y, (volume (orb Ω a T σ t g)).toReal +
      (volume (orb Ω a T σ u (ν - γ - g))).toReal ≤ T := by
    intro g _
    have hd := orb_avoid (g := g) (g' := ν - γ - g) hΩ ha hσ hT he (by abel) hlt
    have hm : MeasurableSet ((fun z => ξ - z) ⁻¹' orb Ω a T σ u (ν - γ - g)) :=
      (measurable_const.sub measurable_id) (orb_measurable hΩ ha hT u _)
    have := circle_disjoint_le hm hd
    rwa [circle_refl_volume] at this
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [sum_orb_volume hΩ ha hT hσH y t] at hsum
  have hrefl : ∑ g ∈ lab H y, (volume (orb Ω a T σ u (ν - γ - g))).toReal =
      ∑ g ∈ lab H y', (volume (orb Ω a T σ u g)).toReal := by
    rw [sum_lab_refl y (ν - γ) (fun g => (volume (orb Ω a T σ u g)).toReal)]
    congr 2
    rw [hy]; abel
  rw [hrefl, sum_orb_volume hΩ ha hT hσH y' u] at hsum
  have hI := card_lab_mul_index H y
  have hIpos : (0 : ℝ) < H.index := by
    have : H.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
    exact_mod_cast Nat.pos_of_ne_zero this
  unfold str
  rw [← add_div, div_le_div_iff₀ hn hIpos]
  -- hsum : n Σ_y + n Σ_y' ≤ |lab| · n a ;  |lab| · I = n
  have h2 : (n : ℝ) * ((∑ g ∈ lab H y, (volume (win Ω a t g)).toReal +
      ∑ g ∈ lab H y', (volume (win Ω a u g)).toReal) * H.index) ≤ n * (a * n) := by
    calc (n : ℝ) * ((∑ g ∈ lab H y, (volume (win Ω a t g)).toReal +
          ∑ g ∈ lab H y', (volume (win Ω a u g)).toReal) * H.index)
        = (n * ∑ g ∈ lab H y, (volume (win Ω a t g)).toReal +
          n * ∑ g ∈ lab H y', (volume (win Ω a u g)).toReal) * H.index := by ring
      _ ≤ ((lab H y).card * T) * H.index := by gcongr
      _ = n * (a * n) := by rw [← hT, ← hI]; ring
  exact le_of_mul_le_mul_left h2 hn

/-- `|A ∩ (b,d]| = |A ∩ (b,c]| + |A ∩ (c,d]|` for `b ≤ c ≤ d` (real lengths) -/
theorem Ioc_split {A : Set ℝ} (hA : MeasurableSet A) {b c d : ℝ} (hbc : b ≤ c) (hcd : c ≤ d) :
    (volume (A ∩ Ioc b d)).toReal = (volume (A ∩ Ioc b c)).toReal + (volume (A ∩ Ioc c d)).toReal := by
  have hu : A ∩ Ioc b d = (A ∩ Ioc b c) ∪ (A ∩ Ioc c d) := by
    rw [← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc hbc hcd]
  have hdis : Disjoint (A ∩ Ioc b c) (A ∩ Ioc c d) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_right inter_subset_right
  have hf : ∀ x y : ℝ, volume (A ∩ Ioc x y) ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
  rw [hu, measure_union hdis (hA.inter measurableSet_Ioc), ENNReal.toReal_add (hf _ _) (hf _ _)]

/-- `(Ω_g ∩ (b,c]) + a ⊆ Ω_{g+σ} ∩ (b+a, c+a]` in length -/
theorem shift_le {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν) (hσ : a ∈ Ω σ) (g : Q)
    (b c : ℝ) : (volume (Ω g ∩ Ioc b c)).toReal ≤ (volume (Ω (g + σ) ∩ Ioc (b + a) (c + a))).toReal := by
  have hsub : (fun x => x + a) '' (Ω g ∩ Ioc b c) ⊆ Ω (g + σ) ∩ Ioc (b + a) (c + a) := by
    rintro _ ⟨x, ⟨hx, hb, hc⟩, rfl⟩
    exact ⟨hΩ.additive _ _ _ _ hx hσ, by linarith, by linarith⟩
  have hv : volume ((fun x => x + a) '' (Ω g ∩ Ioc b c)) = volume (Ω g ∩ Ioc b c) := by
    rw [image_add_right, measure_preimage_add_right]
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  · rw [← hv]; exact measure_mono hsub

/-- **lem:cj-d23-classstrips (i)**: `v ↦ str(c;v)` is nondecreasing (for `σ ∈ H`). -/
theorem classstrips_i {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q} (hΩ : TargetAdmissible Ω ν) (ha : 0 ≤ a)
    (hσ : a ∈ Ω σ) {H : AddSubgroup Q} (hσH : σ ∈ H) (y : Q ⧸ H) {s t : ℝ} (hst : s ≤ t) :
    str Ω a H y s ≤ str Ω a H y t := by
  unfold str
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hm : ∀ g, MeasurableSet (Ω g) := fun g => (hΩ.closed g).measurableSet
  -- per label: `L(t-a,t] - L(s-a,s] = L(s,t] - L(s-a,t-a]`
  have key : ∀ g, (volume (win Ω a t g)).toReal - (volume (win Ω a s g)).toReal =
      (volume (Ω g ∩ Ioc s t)).toReal - (volume (Ω g ∩ Ioc (s - a) (t - a))).toReal := by
    intro g
    unfold win
    have h1 := Ioc_split (hm g) (show s - a ≤ t - a by linarith) (show t - a ≤ t by linarith)
    have h2 := Ioc_split (hm g) (show s - a ≤ s by linarith) hst
    linarith
  -- the shifted class sum
  have hsh : ∑ g ∈ lab H y, (volume (Ω g ∩ Ioc (s - a) (t - a))).toReal ≤
      ∑ g ∈ lab H y, (volume (Ω g ∩ Ioc s t)).toReal := by
    calc ∑ g ∈ lab H y, (volume (Ω g ∩ Ioc (s - a) (t - a))).toReal
        ≤ ∑ g ∈ lab H y, (volume (Ω (g + σ) ∩ Ioc s t)).toReal := by
          apply Finset.sum_le_sum; intro g _
          have := shift_le hΩ hσ g (s - a) (t - a)
          simpa using this
      _ = ∑ g ∈ lab H y, (volume (Ω g ∩ Ioc s t)).toReal := by
          have := sum_lab_sub y (H.neg_mem hσH) (fun g => (volume (Ω g ∩ Ioc s t)).toReal)
          simpa [sub_neg_eq_add] using this
  have := Finset.sum_congr rfl (fun g (_ : g ∈ lab H y) => key g)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
  linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.classstrips_ii
#print axioms Shortcut.W8LOW.Low.classstrips_i
