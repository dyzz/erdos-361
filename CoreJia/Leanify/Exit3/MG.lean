module
public import Leanify.Cyclic3C.GridSample
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.MetricSpace.Thickening
public import Leanify.Exit3.MixedLev

@[expose] public section


/-! merged module `Leanify.Exit3.MG` (cj_cluster): `Leanify.Exit3.Grid`, `Leanify.Exit3.GridSum`, `Leanify.Exit3.MGDiscrete`, `Leanify.Exit3.MG` -/

section
-- from `Leanify.Exit3.Grid`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise

namespace Leanify.Exit3

/-- Normalized mass of a `G`-labelled family. -/
def mass {G : Type*} [Fintype G] (A : G → Set ℝ) : ℝ :=
  (∑ g, (volume (A g)).toReal) / Fintype.card G

/-- A surjective labelling of `ℕ` with period `|G|`. -/
structure Labelling (G : Type*) [AddCommGroup G] [Fintype G] where
  f : ℕ →+ G
  surj : Function.Surjective f
  period : f (Fintype.card G) = 0

namespace Labelling

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (lab : Labelling G)


theorem f_mod (a : ℕ) : lab.f a = lab.f (a % Fintype.card G) := by
  conv_lhs => rw [← Nat.mod_add_div a (Fintype.card G)]
  rw [map_add, show (Fintype.card G * (a / Fintype.card G) : ℕ) =
      (a / Fintype.card G) • Fintype.card G from by rw [smul_eq_mul, mul_comm],
    map_nsmul, lab.period, smul_zero, add_zero]

theorem f_add_mul (a t : ℕ) : lab.f (a + Fintype.card G * t) = lab.f a := by
  rw [map_add, show (Fintype.card G * t : ℕ) = t • Fintype.card G from by
      rw [smul_eq_mul, mul_comm], map_nsmul, lab.period, smul_zero, add_zero]

theorem injOn_range : Set.InjOn lab.f (Finset.range (Fintype.card G) : Set ℕ) := by
  classical
  have hsurj : (Finset.range (Fintype.card G)).image lab.f = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro g
    obtain ⟨a, rfl⟩ := lab.surj g
    exact Finset.mem_image.mpr ⟨a % Fintype.card G,
      Finset.mem_range.mpr (Nat.mod_lt _ (Fintype.card_pos (α := G))), (lab.f_mod a).symm⟩
  have hcard : ((Finset.range (Fintype.card G)).image lab.f).card =
      (Finset.range (Fintype.card G)).card := by
    rw [hsurj, Finset.card_univ, Finset.card_range]
  exact Finset.injOn_of_card_image_eq hcard

theorem mod_eq_of_f_eq {a b : ℕ} (h : lab.f a = lab.f b) :
    a % Fintype.card G = b % Fintype.card G := by
  apply lab.injOn_range
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (Fintype.card_pos (α := G))))
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (Fintype.card_pos (α := G))))
  · rw [← lab.f_mod, ← lab.f_mod, h]

/-- Distinct integers with the same label differ by at least `|G|`. -/
theorem sep {a b : ℕ} (h : lab.f a = lab.f b) (hab : a < b) :
    a + Fintype.card G ≤ b := by
  have hm := lab.mod_eq_of_f_eq h
  have h1 := Nat.mod_add_div a (Fintype.card G)
  have h2 := Nat.mod_add_div b (Fintype.card G)
  have hq : a / Fintype.card G < b / Fintype.card G := by
    by_contra hc
    push Not at hc
    have : Fintype.card G * (b / Fintype.card G) ≤ Fintype.card G * (a / Fintype.card G) :=
      Nat.mul_le_mul_left _ hc
    omega
  have : Fintype.card G * (a / Fintype.card G) + Fintype.card G ≤
      Fintype.card G * (b / Fintype.card G) := by
    have := Nat.mul_le_mul_left (Fintype.card G) hq
    rw [Nat.mul_succ] at this
    exact this
  omega

/-- A representative of each label below `|G|`. -/
theorem exists_rep (g : G) : ∃ r : ℕ, r < Fintype.card G ∧ lab.f r = g := by
  obtain ⟨a, rfl⟩ := lab.surj g
  exact ⟨a % Fintype.card G, Nat.mod_lt _ (Fintype.card_pos (α := G)), (lab.f_mod a).symm⟩

/-- Downward rounding in a label class. -/
theorem exists_lower {N t : ℝ} (g : G) (ht : (Fintype.card G : ℝ) ≤ N * t) :
    ∃ a : ℕ, lab.f a = g ∧ (a : ℝ) ≤ N * t ∧ N * t < (a : ℝ) + Fintype.card G := by
  obtain ⟨r, hr, hrg⟩ := lab.exists_rep g
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos (α := G))
  have hrR : (r : ℝ) < Fintype.card G := by exact_mod_cast hr
  have hpos : 0 ≤ (N * t - r) / Fintype.card G := div_nonneg (by linarith) hn.le
  let m := ⌊(N * t - r) / Fintype.card G⌋₊
  have hm1 : (m : ℝ) ≤ (N * t - r) / Fintype.card G := Nat.floor_le hpos
  have hm2 : (N * t - r) / Fintype.card G < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨r + Fintype.card G * m, by rw [lab.f_add_mul, hrg], ?_, ?_⟩
  · push_cast
    have := (le_div_iff₀ hn).mp hm1
    nlinarith
  · push_cast
    have := (div_lt_iff₀ hn).mp hm2
    nlinarith

/-- An integer of each label in `[N x, N x + |G|]`. -/
theorem exists_in {N x : ℝ} (g : G) (hN : 0 ≤ N * x) :
    ∃ a : ℕ, lab.f a = g ∧ N * x < (a : ℝ) ∧ (a : ℝ) ≤ N * x + Fintype.card G := by
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos (α := G))
  obtain ⟨a, ha, h1, h2⟩ := lab.exists_lower (N := 1) (t := N * x + Fintype.card G) g
    (by linarith)
  refine ⟨a, ha, by linarith, by linarith⟩

end Labelling

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Samples of a family: grid integers `a ≤ B` whose cell `[a, a+|G|)` contains `N y`
for some `y` in the fibre of label `f a`. -/
def samp (lab : Labelling G) (A : G → Set ℝ) (N B : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (B + 1)).filter
    (fun a => ∃ y ∈ A (lab.f a), (a : ℝ) ≤ N * y ∧ N * y < (a : ℝ) + Fintype.card G)

theorem mem_samp (lab : Labelling G) (A : G → Set ℝ) (N B a : ℕ) :
    a ∈ samp lab A N B ↔ a ≤ B ∧
      ∃ y ∈ A (lab.f a), (a : ℝ) ≤ N * y ∧ N * y < (a : ℝ) + Fintype.card G := by
  classical
  simp only [samp, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- **Lower count.** -/
theorem card_samp_ge (lab : Labelling G) (A : G → Set ℝ) {N B : ℕ} (hN : 0 < N)
    {R : ℝ} (hA : ∀ g, A g ⊆ Icc 0 R) (hB : (N : ℝ) * R ≤ B) :
    (N : ℝ) * mass A - Fintype.card G ≤ (samp lab A N B).card := by
  classical
  set n : ℕ := Fintype.card G with hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (Fintype.card_pos (α := G))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set S := samp lab A N B
  have hfin (g : G) : volume (A g) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hA g))
  have hper (g : G) : (volume (A g)).toReal ≤
      ((S.filter (fun a : ℕ => lab.f a = g)).card : ℝ) * n / N + n / N := by
    have hsplit : A g ⊆ (A g ∩ Ici ((n : ℝ) / N)) ∪ Ico 0 ((n : ℝ) / N) := by
      intro y hy
      by_cases h : (n : ℝ) / N ≤ y
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨(hA g hy).1, lt_of_not_ge h⟩
    have hcov : (volume (A g ∩ Ici ((n : ℝ) / N))).toReal ≤
        ((S.filter (fun a : ℕ => lab.f a = g)).card : ℝ) * n / N := by
      apply Leanify.Cyclic3C.grid_cover_volume_le hNR hnR.le
      intro y hy
      have hyN : (n : ℝ) ≤ N * y := by
        have := (div_le_iff₀ hNR).mp hy.2
        linarith
      obtain ⟨a, ha, h1, h2⟩ := lab.exists_lower (N := N) (t := y) g hyN
      refine ⟨a, Finset.mem_filter.mpr ⟨?_, ha⟩, ?_, ?_⟩
      · rw [mem_samp]
        refine ⟨?_, y, by rw [ha]; exact hy.1, h1, h2⟩
        have hyR := (hA g hy.1).2
        have : (a : ℝ) ≤ B := by nlinarith
        exact_mod_cast this
      · rw [div_le_iff₀ hNR]; linarith
      · rw [lt_div_iff₀ hNR]; linarith
    have hm := measure_mono (μ := volume) hsplit
    have hu := measure_union_le (μ := volume) (A g ∩ Ici ((n : ℝ) / N)) (Ico 0 ((n : ℝ) / N))
    have h1 : volume (A g ∩ Ici ((n : ℝ) / N)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hfin g) (measure_mono inter_subset_left)
    have h2 : volume (Ico (0 : ℝ) ((n : ℝ) / N)) = ENNReal.ofReal (n / N) := by
      rw [Real.volume_Ico, sub_zero]
    have htot := (ENNReal.toReal_mono (by rw [h2]; exact ENNReal.add_ne_top.mpr ⟨h1, ENNReal.ofReal_ne_top⟩) (hm.trans hu))
    rw [ENNReal.toReal_add h1 (by rw [h2]; exact ENNReal.ofReal_ne_top), h2,
      ENNReal.toReal_ofReal (by positivity)] at htot
    linarith
  have hcard : (∑ g : G, ((S.filter (fun a : ℕ => lab.f a = g)).card : ℝ)) = (S.card : ℝ) := by
    have hc := Finset.card_eq_sum_card_fiberwise (f := fun a : ℕ => lab.f a) (s := S)
      (t := Finset.univ) (by simp)
    exact_mod_cast hc.symm
  have hsum : (∑ g, (volume (A g)).toReal) ≤ (S.card : ℝ) * n / N + n * (n / N) := by
    calc (∑ g, (volume (A g)).toReal)
        ≤ ∑ g : G, (((S.filter (fun a : ℕ => lab.f a = g)).card : ℝ) * n / N + n / N) :=
          Finset.sum_le_sum (fun g _ => hper g)
      _ = (S.card : ℝ) * n / N + n * (n / N) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.sum_div, ← Finset.sum_mul, hcard]
  unfold mass
  rw [← hn]
  have : (∑ g, (volume (A g)).toReal) / n ≤ (S.card : ℝ) / N + n / N := by
    rw [div_le_iff₀ hnR]
    calc (∑ g, (volume (A g)).toReal) ≤ (S.card : ℝ) * n / N + n * (n / N) := hsum
      _ = ((S.card : ℝ) / N + n / N) * n := by ring
  have h3 := (mul_le_mul_of_nonneg_left this hNR.le)
  have h4 : (N : ℝ) * ((S.card : ℝ) / N + n / N) = S.card + n := by field_simp
  linarith

end Leanify.Exit3
end
end

section
-- from `Leanify.Exit3.GridSum`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Pointwise

namespace Leanify.Exit3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Upper count**: integers each within `c` (in grid units) of `N • T`. -/
theorem card_le_of_near (lab : Labelling G) (T : G → Set ℝ)
    (hT : ∀ g, Bornology.IsBounded (T g)) (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    {c : ℝ} (hc : 0 ≤ c)
    (hnear : ∀ a ∈ S, ∃ y ∈ T (lab.f a), |(a : ℝ) - N * y| ≤ c) :
    (S.card : ℝ) ≤ N * mass (fun g => Metric.cthickening ((c + Fintype.card G) / N) (T g)) := by
  classical
  set n : ℕ := Fintype.card G with hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (Fintype.card_pos (α := G))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set δ : ℝ := (c + n) / N with hδ
  have hδ0 : 0 ≤ δ := by positivity
  let cell : ℕ → Set ℝ := fun a => Ico ((a : ℝ) / N) (((a : ℝ) + n) / N)
  have hper (g : G) : ((S.filter (fun a : ℕ => lab.f a = g)).card : ℝ) * (n / N) ≤
      (volume (Metric.cthickening δ (T g))).toReal := by
    set Sg := S.filter (fun a : ℕ => lab.f a = g)
    have hdisj : (Sg : Set ℕ).PairwiseDisjoint cell := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      rw [Function.onFun, Set.disjoint_left]
      intro z hza hzb
      rcases lt_or_gt_of_ne hab with h | h
      · have hs := lab.sep (ha'.trans hb'.symm) h
        have hsR : (a : ℝ) + n ≤ b := by exact_mod_cast hs
        have h1 := hza.2
        have h2 := hzb.1
        have : ((a : ℝ) + n) / N ≤ (b : ℝ) / N := div_le_div_of_nonneg_right hsR hNR.le
        linarith
      · have hs := lab.sep (hb'.trans ha'.symm) h
        have hsR : (b : ℝ) + n ≤ a := by exact_mod_cast hs
        have h1 := hzb.2
        have h2 := hza.1
        have : ((b : ℝ) + n) / N ≤ (a : ℝ) / N := div_le_div_of_nonneg_right hsR hNR.le
        linarith
    have hsub : (⋃ a ∈ Sg, cell a) ⊆ Metric.cthickening δ (T g) := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp hz
      have hag := (Finset.mem_filter.mp ha).2
      obtain ⟨y, hy, hay⟩ := hnear a (Finset.mem_filter.mp ha).1
      rw [hag] at hy
      apply Metric.mem_cthickening_of_dist_le z y δ (T g) hy
      rw [Real.dist_eq]
      have h1 := hza.1
      have h2 := hza.2
      have h1' : (a : ℝ) ≤ N * z := by rw [div_le_iff₀ hNR] at h1; linarith
      have h2' : N * z < (a : ℝ) + n := by rw [lt_div_iff₀ hNR] at h2; linarith
      have hza' : |(N : ℝ) * z - a| ≤ n := by rw [abs_le]; constructor <;> linarith
      have hNzy : |(N : ℝ) * z - N * y| ≤ c + n := by
        calc |(N : ℝ) * z - N * y| = |((N : ℝ) * z - a) + ((a : ℝ) - N * y)| := by ring_nf
          _ ≤ |(N : ℝ) * z - a| + |(a : ℝ) - N * y| := abs_add_le _ _
          _ ≤ n + c := add_le_add hza' hay
          _ = c + n := by ring
      have heq : z - y = ((N : ℝ) * z - N * y) / N := by field_simp
      rw [heq, abs_div, abs_of_pos hNR, hδ]
      exact div_le_div_of_nonneg_right hNzy hNR.le
    have hvol : volume (⋃ a ∈ Sg, cell a) = (Sg.card : ℝ≥0∞) * ENNReal.ofReal (n / N) := by
      rw [measure_biUnion_finset hdisj (fun a _ => measurableSet_Ico)]
      have hlen (a : ℕ) : volume (cell a) = ENNReal.ofReal (n / N) := by
        simp only [cell]
        rw [Real.volume_Ico]
        congr 1
        ring
      simp_rw [hlen]
      simp
    have hfin : volume (Metric.cthickening δ (T g)) ≠ ⊤ :=
      ((hT g).cthickening).measure_lt_top.ne
    have hle := ENNReal.toReal_mono hfin (hvol ▸ measure_mono hsub)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at hle
  have hcard : (∑ g : G, ((S.filter (fun a : ℕ => lab.f a = g)).card : ℝ)) = (S.card : ℝ) := by
    have hc := Finset.card_eq_sum_card_fiberwise (f := fun a : ℕ => lab.f a) (s := S)
      (t := Finset.univ) (by simp)
    exact_mod_cast hc.symm
  have hsum : (S.card : ℝ) * (n / N) ≤
      ∑ g, (volume (Metric.cthickening δ (T g))).toReal := by
    rw [← hcard, Finset.sum_mul]
    exact Finset.sum_le_sum (fun g _ => hper g)
  unfold mass
  rw [← hn]
  rw [mul_div_assoc', le_div_iff₀ hnR]
  have : (S.card : ℝ) * n ≤ N * ∑ g, (volume (Metric.cthickening δ (T g))).toReal := by
    have h := mul_le_mul_of_nonneg_left hsum hNR.le
    have he : (N : ℝ) * ((S.card : ℝ) * (n / N)) = (S.card : ℝ) * n := by field_simp
    linarith
  linarith

/-- Fibrewise sumset of two labelled families. -/
def fsum (A B : G → Set ℝ) : G → Set ℝ := fun q => ⋃ g, A g + B (q - g)

/-- `X + k E`, fibrewise. -/
def fiter (X E : G → Set ℝ) : ℕ → G → Set ℝ
  | 0 => X
  | k + 1 => fsum (fiter X E k) E

theorem mem_fsum_of {A B : G → Set ℝ} {g h : G} {x y : ℝ} (hx : x ∈ A g) (hy : y ∈ B h) :
    x + y ∈ fsum A B (g + h) :=
  Set.mem_iUnion.mpr ⟨g, Set.add_mem_add hx (by rwa [add_sub_cancel_left])⟩

theorem fsum_compact {A B : G → Set ℝ} (hA : ∀ g, IsCompact (A g)) (hB : ∀ g, IsCompact (B g))
    (q : G) : IsCompact (fsum A B q) :=
  isCompact_iUnion (fun g => (hA g).add (hB (q - g)))

theorem fiter_compact {X E : G → Set ℝ} (hX : ∀ g, IsCompact (X g)) (hE : ∀ g, IsCompact (E g)) :
    ∀ k q, IsCompact (fiter X E k q) := by
  intro k
  induction k with
  | zero => exact hX
  | succ k ih => exact fsum_compact ih hE

/-- Near points propagate through sums. -/
theorem near_add (lab : Labelling G) {A B : G → Set ℝ} {S T : Finset ℕ} {N : ℕ} {c1 c2 : ℝ}
    (hS : ∀ a ∈ S, ∃ y ∈ A (lab.f a), |(a : ℝ) - N * y| ≤ c1)
    (hT : ∀ b ∈ T, ∃ y ∈ B (lab.f b), |(b : ℝ) - N * y| ≤ c2) :
    ∀ z ∈ S + T, ∃ y ∈ fsum A B (lab.f z), |(z : ℝ) - N * y| ≤ c1 + c2 := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨ya, hya, h1⟩ := hS a ha
  obtain ⟨yb, hyb, h2⟩ := hT b hb
  refine ⟨ya + yb, ?_, ?_⟩
  · rw [map_add]; exact mem_fsum_of hya hyb
  · push_cast
    calc |(a : ℝ) + b - N * (ya + yb)| = |((a : ℝ) - N * ya) + ((b : ℝ) - N * yb)| := by ring_nf
      _ ≤ |(a : ℝ) - N * ya| + |(b : ℝ) - N * yb| := abs_add_le _ _
      _ ≤ c1 + c2 := add_le_add h1 h2

theorem near_iter (lab : Labelling G) {X E : G → Set ℝ} {SX SE : Finset ℕ} {N : ℕ} {c : ℝ}
    (hX : ∀ a ∈ SX, ∃ y ∈ X (lab.f a), |(a : ℝ) - N * y| ≤ c)
    (hE : ∀ a ∈ SE, ∃ y ∈ E (lab.f a), |(a : ℝ) - N * y| ≤ c) :
    ∀ k, ∀ z ∈ SX + k • SE, ∃ y ∈ fiter X E k (lab.f z), |(z : ℝ) - N * y| ≤ (k + 1) * c := by
  intro k
  induction k with
  | zero =>
      intro z hz
      simp only [zero_smul, add_zero] at hz
      obtain ⟨y, hy, h⟩ := hX z hz
      exact ⟨y, hy, by simpa using h⟩
  | succ k ih =>
      intro z hz
      rw [succ_nsmul, ← add_assoc] at hz
      obtain ⟨y, hy, h⟩ := near_add lab ih hE z hz
      refine ⟨y, hy, ?_⟩
      push_cast
      linarith

/-- Right shift of a family by `[0,s]`. -/
def shift (A : G → Set ℝ) (s : ℝ) : G → Set ℝ := fun g => A g + Icc 0 s

theorem subset_shift (A : G → Set ℝ) {s : ℝ} (hs : 0 ≤ s) (g : G) : A g ⊆ shift A s g := by
  intro x hx
  exact ⟨x, hx, 0, ⟨le_rfl, hs⟩, add_zero x⟩

theorem shift_compact {A : G → Set ℝ} (hA : ∀ g, IsCompact (A g)) (s : ℝ) (g : G) :
    IsCompact (shift A s g) := (hA g).add isCompact_Icc


theorem fiter_shift_subset (X E : G → Set ℝ) (s t : ℝ) (ht : 0 ≤ t) :
    ∀ k q, fiter (shift X s) (shift E t) k q ⊆ fiter X E k q + Icc 0 (s + k * t) := by
  intro k
  induction k with
  | zero => intro q; simp [fiter, shift]
  | succ k ih =>
      intro q z hz
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hz
      obtain ⟨u, hu, v, hv, rfl⟩ := hg
      obtain ⟨x, hx, a, ha, rfl⟩ := ih g hu
      obtain ⟨y, hy, b, hb, rfl⟩ := hv
      refine ⟨x + y, Set.mem_iUnion.mpr ⟨g, Set.add_mem_add hx hy⟩, a + b,
        ⟨by linarith [ha.1, hb.1], ?_⟩, by ring⟩
      push_cast
      nlinarith [ha.2, hb.2]

theorem add_Icc_subset_cthickening (T : Set ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    T + Icc 0 δ ⊆ Metric.cthickening δ T := by
  rintro z ⟨x, hx, s, hs, rfl⟩
  apply Metric.mem_cthickening_of_dist_le _ x δ T hx
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
  exact hs.2

/-- Continuity of `mass` under shrinking closed thickenings of compact fibres. -/
theorem tendsto_mass_cthickening (T : G → Set ℝ) (hT : ∀ g, IsCompact (T g)) :
    Tendsto (fun δ => mass (fun g => Metric.cthickening δ (T g))) (𝓝 0) (𝓝 (mass T)) := by
  unfold mass
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro g _
  have h := tendsto_measure_cthickening_of_isCompact (μ := volume) (hT g)
  exact (ENNReal.tendsto_toReal (hT g).measure_lt_top.ne).comp h

end Leanify.Exit3
end
end

section
-- from `Leanify.Exit3.MGDiscrete`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators Pointwise

namespace Leanify.Exit3

/-- Telescoped mixed Lev increments. -/
theorem mixed_lev_sum (X A : Finset ℕ) (l : ℕ) (hl : 0 < l) (hX : X.Nonempty)
    (h0 : 0 ∈ A) (hlA : l ∈ A) (hA : ∀ a ∈ A, a ≤ l) (hgcd : A.gcd id = 1) :
    ∀ k : ℕ, X.card + ∑ j ∈ Finset.range k,
        min l ((X.image (fun x : ℕ => (x : ZMod l))).card + (j + 1) * (A.card - 2)) ≤
      (X + k • A).card := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hinc := mixed_lev_increment X A l hl hX h0 hlA hA hgcd (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hinc
      rw [Finset.sum_range_succ]
      omega

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem dvd_card_of_two_samples {D a : ℕ} (h1 : D ∣ a) (h2 : D ∣ a + Fintype.card G) :
    D ∣ Fintype.card G := (Nat.dvd_add_right h1).mp h2

/-- **gcd of samples.** -/
theorem samp_gcd_eq_one (lab : Labelling G) (E : G → Set ℝ) {N B : ℕ} {s ρ : ℝ}
    (hN : 0 < N) (hs : 2 * (Fintype.card G : ℝ) ≤ N * s)
    (hE : ∀ g, E g ⊆ Icc 0 ρ) (hB : (N : ℝ) * (ρ + s) ≤ B) (h0E : (0 : ℝ) ∈ E 0)
    (hgen : AddSubgroup.closure {g | (E g).Nonempty} = ⊤) :
    (samp lab (shift E s) N B).gcd id = 1 := by
  classical
  set n := Fintype.card G with hn
  set A := samp lab (shift E s) N B
  set D := A.gcd id with hDdef
  have hnpos : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpair : ∀ g, (E g).Nonempty → ∃ a : ℕ, lab.f a = g ∧ a ∈ A ∧ a + n ∈ A := by
    intro g ⟨x, hx⟩
    have hx0 := (hE g hx).1
    have hxρ := (hE g hx).2
    obtain ⟨a, ha, h1, h2⟩ := lab.exists_in (N := N) (x := x) g (by positivity)
    have hmem (b : ℕ) (hbg : lab.f b = g) (hb1 : (N : ℝ) * x ≤ b)
        (hb2 : (b : ℝ) ≤ N * x + 2 * n) : b ∈ A := by
      rw [mem_samp]
      have hy1 : x ≤ (b : ℝ) / N := by rw [le_div_iff₀ hNR]; linarith
      have hy2 : (b : ℝ) / N ≤ x + s := by rw [div_le_iff₀ hNR]; nlinarith
      refine ⟨?_, (b : ℝ) / N, ?_, ?_, ?_⟩
      · have : (b : ℝ) ≤ B := by nlinarith
        exact_mod_cast this
      · rw [hbg]
        exact ⟨x, hx, (b : ℝ) / N - x, ⟨by linarith, by linarith⟩, by ring⟩
      · rw [mul_div_cancel₀ _ hNR.ne']
      · rw [mul_div_cancel₀ _ hNR.ne']; linarith
    refine ⟨a, ha, hmem a ha h1.le (by linarith), hmem (a + n) ?_ ?_ ?_⟩
    · have := lab.f_add_mul a 1
      rw [mul_one] at this
      rw [this, ha]
    · push_cast; linarith
    · push_cast; linarith
  have hDdvd : ∀ a ∈ A, D ∣ a := fun a ha => Finset.gcd_dvd ha
  have hDn : D ∣ n := by
    obtain ⟨a, _, ha, han⟩ := hpair 0 ⟨0, h0E⟩
    exact dvd_card_of_two_samples (hDdvd a ha) (hDdvd _ han)
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDn hnpos
  -- all nonempty labels lie in the cyclic subgroup generated by `f D`
  have hlab : ∀ g, (E g).Nonempty → g ∈ AddSubgroup.zmultiples (lab.f D) := by
    intro g hg
    obtain ⟨a, ha, haA, _⟩ := hpair g hg
    obtain ⟨t, rfl⟩ := hDdvd a haA
    rw [← ha, AddSubgroup.mem_zmultiples_iff]
    refine ⟨(t : ℤ), ?_⟩
    rw [natCast_zsmul, ← map_nsmul, smul_eq_mul, mul_comm]
  have htop : AddSubgroup.zmultiples (lab.f D) = ⊤ := by
    apply top_unique
    rw [← hgen]
    exact (AddSubgroup.closure_le _).mpr (fun g hg => hlab g hg)
  have hord : (n / D) • lab.f D = 0 := by
    rw [← map_nsmul, smul_eq_mul, Nat.div_mul_cancel hDn]
    exact lab.period
  have hle : addOrderOf (lab.f D) ≤ n / D :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hnpos hDn) hDpos) (addOrderOf_dvd_of_nsmul_eq_zero hord)
  have hcard : addOrderOf (lab.f D) = n := by
    rw [← Nat.card_zmultiples, htop, AddSubgroup.card_top, Nat.card_eq_fintype_card]
  rw [hcard] at hle
  by_contra hD1
  have hD2 : 2 ≤ D := by omega
  have : n / D < n := Nat.div_lt_self hnpos (by omega)
  omega

end Leanify.Exit3
end
end

section
-- from `Leanify.Exit3.MG`
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators Pointwise

namespace Leanify.Exit3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem mass_mono {A B : G → Set ℝ} (hAB : ∀ g, A g ⊆ B g) (hB : ∀ g, volume (B g) ≠ ⊤) :
    mass A ≤ mass B := by
  unfold mass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum (fun g _ => ENNReal.toReal_mono (hB g) (measure_mono (hAB g)))

theorem min_sub_le (ρ u t : ℝ) (ht : 0 ≤ t) : min ρ u - t ≤ min ρ (u - t) := by
  rcases le_total ρ (u - t) with h | h
  · rw [min_eq_left h]; linarith [min_le_left ρ u]
  · rw [min_eq_right h]; linarith [min_le_right ρ u]

/-- A limit criterion. -/
theorem le_of_tendsto_approx {f : ℝ → ℝ} {m R : ℝ} (hf : Tendsto f (𝓝 0) (𝓝 m))
    (h : ∀ η > 0, ∀ δ0 > 0, ∃ δ, 0 ≤ δ ∧ δ < δ0 ∧ R - η ≤ f δ) : R ≤ m := by
  by_contra hlt
  push Not at hlt
  set η := (R - m) / 2 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  obtain ⟨δ0, hδ0, hball⟩ := Metric.tendsto_nhds_nhds.mp hf η hηpos
  obtain ⟨δ, hδ, hδlt, hR⟩ := h η hηpos δ0 hδ0
  have hlt' := hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ]; exact hδlt)
  rw [Real.dist_eq] at hlt'
  have := (abs_lt.mp hlt').2
  linarith

/-- The finite-`N` inequality. -/
theorem mixed_growth_finite (lab : Labelling G) (X E : G → Set ℝ) {ρ ε : ℝ}
    (hXc : ∀ g, IsCompact (X g)) (hEc : ∀ g, IsCompact (E g))
    (hX : ∀ g, X g ⊆ Icc 0 ρ) (hE : ∀ g, E g ⊆ Icc 0 ρ)
    (h0E : (0 : ℝ) ∈ E 0) (hρE : ∃ g, ρ ∈ E g)
    (hgen : AddSubgroup.closure {g | (E g).Nonempty} = ⊤)
    (hXne : ∃ g, (X g).Nonempty) (k N : ℕ) (hN : 0 < N)
    (hε : 0 < ε) (hNε : 2 * (Fintype.card G : ℝ) ≤ N * ε) :
    mass X + ∑ j ∈ Finset.range k, min ρ (mass X + (j + 1) * mass E) -
        ((Fintype.card G : ℝ) + ∑ j ∈ Finset.range k,
          ((Fintype.card G : ℝ) + (j + 1) * ((Fintype.card G : ℝ) + 2))) / N ≤
      mass (fun q => Metric.cthickening
        (((k : ℝ) + 2) * Fintype.card G / N + (2 * k + 1) * ε) (fiter X E k q)) := by
  classical
  set n : ℕ := Fintype.card G with hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (Fintype.card_pos (α := G))
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ0 : 0 ≤ ρ := (hE 0 h0E).1.trans (hE 0 h0E).2
  set B : ℕ := ⌈(N : ℝ) * (ρ + 2 * ε)⌉₊ with hBdef
  have hB : (N : ℝ) * (ρ + 2 * ε) ≤ B := Nat.le_ceil _
  set A := samp lab (shift E (2 * ε)) N B with hAdef
  set SX := samp lab (shift X ε) N B with hSXdef
  have hEs : ∀ g, shift E (2 * ε) g ⊆ Icc 0 (ρ + 2 * ε) := by
    rintro g z ⟨x, hx, s, hs, rfl⟩
    exact ⟨by linarith [(hE g hx).1, hs.1], by linarith [(hE g hx).2, hs.2]⟩
  have hXs : ∀ g, shift X ε g ⊆ Icc 0 (ρ + 2 * ε) := by
    rintro g z ⟨x, hx, s, hs, rfl⟩
    exact ⟨by linarith [(hX g hx).1, hs.1], by linarith [(hX g hx).2, hs.2]⟩
  -- basic facts about `A`
  have h0A : 0 ∈ A := by
    rw [hAdef, mem_samp]
    refine ⟨Nat.zero_le _, 0, ?_, ?_, ?_⟩
    · rw [map_zero]
      exact ⟨0, h0E, 0, ⟨le_rfl, by linarith⟩, by simp⟩
    · simp
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      exact hnR
  set L := A.max' ⟨0, h0A⟩ with hLdef
  have hLA : L ∈ A := Finset.max'_mem _ _
  have hAL : ∀ a ∈ A, a ≤ L := fun a ha => Finset.le_max' _ a ha
  have hLρ : (N : ℝ) * (ρ + 2 * ε) - n < L := by
    obtain ⟨g, hg⟩ := hρE
    obtain ⟨a, ha, h1, h2⟩ := lab.exists_lower (N := N) (t := ρ + 2 * ε) g (by nlinarith)
    have haA : a ∈ A := by
      rw [hAdef, mem_samp]
      refine ⟨by exact_mod_cast h1.trans hB, ρ + 2 * ε, ?_, h1, h2⟩
      rw [ha]
      exact ⟨ρ, hg, 2 * ε, ⟨by linarith, le_rfl⟩, rfl⟩
    have := hAL a haA
    have hcast : (a : ℝ) ≤ L := by exact_mod_cast this
    linarith
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := by nlinarith
    exact_mod_cast this
  have hgcd : A.gcd id = 1 :=
    samp_gcd_eq_one lab E hN (by nlinarith) hE (by nlinarith) h0E hgen
  -- `SX` is nonempty and lies below `L`
  have hSXne : SX.Nonempty := by
    obtain ⟨g, x, hx⟩ := hXne
    obtain ⟨a, ha, h1, h2⟩ := lab.exists_in (N := N) (x := x) g
      (mul_nonneg hNR.le (hX g hx).1)
    refine ⟨a, ?_⟩
    rw [hSXdef, mem_samp]
    have hy1 : x ≤ (a : ℝ) / N := by rw [le_div_iff₀ hNR]; linarith
    have hy2 : (a : ℝ) / N ≤ x + ε := by rw [div_le_iff₀ hNR]; nlinarith
    refine ⟨?_, (a : ℝ) / N, ?_, by rw [mul_div_cancel₀ _ hNR.ne'],
      by rw [mul_div_cancel₀ _ hNR.ne']; linarith⟩
    · have : (a : ℝ) ≤ B := by nlinarith [(hX g hx).2]
      exact_mod_cast this
    · rw [ha]; exact ⟨x, hx, (a : ℝ) / N - x, ⟨by linarith, by linarith⟩, by ring⟩
  have hSXL : ∀ a ∈ SX, a < L := by
    intro a ha
    rw [hSXdef, mem_samp] at ha
    obtain ⟨_, y, ⟨x, hx, s, hs, rfl⟩, h1, _⟩ := ha
    have : (a : ℝ) < L := by nlinarith [(hX _ hx).2, hs.2]
    exact_mod_cast this
  have himg : (SX.image (fun x : ℕ => (x : ZMod L))).card = SX.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have h := (ZMod.natCast_eq_natCast_iff' a b L).mp hab
    rwa [Nat.mod_eq_of_lt (hSXL a ha), Nat.mod_eq_of_lt (hSXL b hb)] at h
  -- discrete telescoping
  have htel := mixed_lev_sum SX A L hLpos hSXne h0A hLA hAL hgcd k
  rw [himg] at htel
  -- upper count
  have hnearA : ∀ a ∈ A, ∃ y ∈ shift E (2 * ε) (lab.f a), |(a : ℝ) - N * y| ≤ n := by
    intro a ha
    rw [hAdef, mem_samp] at ha
    obtain ⟨_, y, hy, h1, h2⟩ := ha
    exact ⟨y, hy, by rw [abs_le]; constructor <;> linarith⟩
  have hnearX : ∀ a ∈ SX, ∃ y ∈ shift X ε (lab.f a), |(a : ℝ) - N * y| ≤ n := by
    intro a ha
    rw [hSXdef, mem_samp] at ha
    obtain ⟨_, y, hy, h1, h2⟩ := ha
    exact ⟨y, hy, by rw [abs_le]; constructor <;> linarith⟩
  set T' := fiter (shift X ε) (shift E (2 * ε)) k with hT'
  have hT'c : ∀ q, IsCompact (T' q) :=
    fiter_compact (shift_compact hXc ε) (shift_compact hEc (2 * ε)) k
  have hupper := card_le_of_near lab T' (fun q => (hT'c q).isBounded) (SX + k • A) hN
    (by positivity : (0 : ℝ) ≤ (k + 1) * n) (near_iter lab hnearX hnearA k)
  -- compare thickenings
  set T := fiter X E k with hT
  have hTc : ∀ q, IsCompact (T q) := fiter_compact hXc hEc k
  have hsubT : ∀ q, Metric.cthickening ((((k : ℝ) + 1) * n + n) / N) (T' q) ⊆
      Metric.cthickening (((k : ℝ) + 2) * n / N + (2 * k + 1) * ε) (T q) := by
    intro q
    have h1 : T' q ⊆ Metric.cthickening ((2 * k + 1) * ε) (T q) := by
      have := fiter_shift_subset X E ε (2 * ε) (by linarith) k q
      refine this.trans ?_
      have he : ε + (k : ℝ) * (2 * ε) = (2 * k + 1) * ε := by ring
      rw [he]
      exact add_Icc_subset_cthickening _ (by positivity)
    have h2 := Metric.cthickening_subset_of_subset ((((k : ℝ) + 1) * n + n) / N) h1
    refine h2.trans ?_
    have h3 := Metric.cthickening_cthickening_subset (s := T q)
      (by positivity : (0 : ℝ) ≤ (((k : ℝ) + 1) * n + n) / N) (by positivity : (0 : ℝ) ≤ (2 * k + 1) * ε)
    have he : ((k : ℝ) + 1) * n / N + n / N = ((k : ℝ) + 2) * n / N := by ring
    have he2 : (((k : ℝ) + 1) * n + n) / N + (2 * k + 1) * ε =
        ((k : ℝ) + 2) * n / N + (2 * k + 1) * ε := by ring
    rw [← he2]
    exact h3
  have hmassT : mass (fun q => Metric.cthickening ((((k : ℝ) + 1) * n + n) / N) (T' q)) ≤
      mass (fun q => Metric.cthickening (((k : ℝ) + 2) * n / N + (2 * k + 1) * ε) (T q)) :=
    mass_mono hsubT (fun q => ((hTc q).isBounded.cthickening).measure_lt_top.ne)
  -- lower counts
  have hSXlow := card_samp_ge lab (shift X ε) hN hXs hB
  have hAlow := card_samp_ge lab (shift E (2 * ε)) hN hEs hB
  have hmX : mass X ≤ mass (shift X ε) :=
    mass_mono (fun g => subset_shift X hε.le g)
      (fun g => ((shift_compact hXc ε g).measure_lt_top).ne)
  have hmE : mass E ≤ mass (shift E (2 * ε)) :=
    mass_mono (fun g => subset_shift E (by linarith) g)
      (fun g => ((shift_compact hEc (2 * ε) g).measure_lt_top).ne)
  -- assemble in ℝ
  set mX := mass X
  set mE := mass E
  have hterm : ∀ j : ℕ,
      (N : ℝ) * (min ρ (mX + (j + 1) * mE) - (n + (j + 1) * (n + 2)) / N) ≤
        ((min L (SX.card + (j + 1) * (A.card - 2)) : ℕ) : ℝ) := by
    intro j
    rw [Nat.cast_min]
    have hA2 : (A.card : ℝ) - 2 ≤ ((A.card - 2 : ℕ) : ℝ) := by
      rcases le_or_gt 2 A.card with h | h
      · rw [Nat.cast_sub h]; simp
      · have : (A.card : ℝ) < 2 := by exact_mod_cast h
        have : (0 : ℝ) ≤ ((A.card - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    have hsx : (N : ℝ) * mX - n ≤ SX.card := by nlinarith
    have hac : (N : ℝ) * mE - n ≤ A.card := by nlinarith
    push_cast
    have hmin := min_sub_le ρ (mX + (j + 1) * mE) ((n + (j + 1) * (n + 2)) / N) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hmin hNR.le
    refine hmul.trans ?_
    rw [mul_min_of_nonneg _ _ hNR.le]
    apply min_le_min
    · nlinarith
    · have he : (N : ℝ) * (mX + (j + 1) * mE - (n + (j + 1) * (n + 2)) / N) =
          (N * mX - n) + (j + 1) * (N * mE - n - 2) := by field_simp; ring
      rw [he]
      have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      nlinarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range k) => hterm j)
  have htelR : (SX.card : ℝ) + ∑ j ∈ Finset.range k,
      ((min L (SX.card + (j + 1) * (A.card - 2)) : ℕ) : ℝ) ≤ ((SX + k • A).card : ℝ) := by
    exact_mod_cast htel
  set S1 := ∑ j ∈ Finset.range k, min ρ (mX + (j + 1) * mE) with hS1
  set S2 := ∑ j ∈ Finset.range k, ((n : ℝ) + (j + 1) * (n + 2)) with hS2
  have hsumeq : ∑ j ∈ Finset.range k,
      (N : ℝ) * (min ρ (mX + (j + 1) * mE) - (n + (j + 1) * (n + 2)) / N) = N * S1 - S2 := by
    rw [hS1, hS2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_sub, mul_div_cancel₀ _ hNR.ne']
  have hsx : (N : ℝ) * mX - n ≤ SX.card := by nlinarith
  have hchain : (N : ℝ) * (mX + S1) - n - S2 ≤
      N * mass (fun q => Metric.cthickening (((k : ℝ) + 2) * n / N + (2 * k + 1) * ε) (T q)) := by
    have h1 := hupper.trans (mul_le_mul_of_nonneg_left hmassT hNR.le)
    rw [hsumeq] at hsum
    nlinarith
  have hrw : mX + S1 - (n + S2) / N = ((N : ℝ) * (mX + S1) - n - S2) / N := by
    field_simp
    ring
  rw [hrw, div_le_iff₀ hNR]
  linarith

/-- **M2. Continuous mixed growth (summed form).** -/
theorem mixed_growth (lab : Labelling G) (X E : G → Set ℝ) {ρ : ℝ}
    (hXc : ∀ g, IsCompact (X g)) (hEc : ∀ g, IsCompact (E g))
    (hX : ∀ g, X g ⊆ Icc 0 ρ) (hE : ∀ g, E g ⊆ Icc 0 ρ)
    (h0E : (0 : ℝ) ∈ E 0) (hρE : ∃ g, ρ ∈ E g)
    (hgen : AddSubgroup.closure {g | (E g).Nonempty} = ⊤)
    (hXne : ∃ g, (X g).Nonempty) (k : ℕ) :
    mass X + ∑ j ∈ Finset.range k, min ρ (mass X + (j + 1) * mass E) ≤
      mass (fiter X E k) := by
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hnR : (0 : ℝ) < n := by rw [hn]; exact_mod_cast (Fintype.card_pos (α := G))
  set C : ℝ := n + ∑ j ∈ Finset.range k, (n + (j + 1) * (n + 2)) with hC
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact add_nonneg hnR.le (Finset.sum_nonneg (fun j _ => by positivity))
  apply le_of_tendsto_approx (tendsto_mass_cthickening (fiter X E k) (fiter_compact hXc hEc k))
  intro η hη δ0 hδ0
  have hk : (0 : ℝ) < 2 * k + 1 := by positivity
  set ε := δ0 / (2 * (2 * k + 1)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨N, hNbig⟩ := exists_nat_gt (2 * n / ε + 2 * (k + 2) * n / δ0 + C / η)
  have hN1 : 2 * n / ε < N := by
    have : 0 ≤ 2 * (k + 2) * n / δ0 := by positivity
    have : 0 ≤ C / η := div_nonneg hC0 hη.le
    linarith
  have hN2 : 2 * (k + 2) * n / δ0 < N := by
    have : 0 ≤ 2 * n / ε := by positivity
    have : 0 ≤ C / η := div_nonneg hC0 hη.le
    linarith
  have hN3 : C / η < N := by
    have : 0 ≤ 2 * n / ε := by positivity
    have : 0 ≤ 2 * (k + 2) * n / δ0 := by positivity
    linarith
  have hNR : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN1
  have hN : 0 < N := by exact_mod_cast hNR
  have hNε : 2 * n ≤ N * ε := by
    have := (div_lt_iff₀ hε).mp hN1
    linarith
  have hfin := mixed_growth_finite lab X E hXc hEc hX hE h0E hρE hgen hXne k N hN hε hNε
  refine ⟨((k : ℝ) + 2) * n / N + (2 * k + 1) * ε, by positivity, ?_, ?_⟩
  · have h1 : ((k : ℝ) + 2) * n / N < δ0 / 2 := by
      rw [div_lt_iff₀ hNR]
      have := (div_lt_iff₀ hδ0).mp hN2
      nlinarith
    have h2 : (2 * (k : ℝ) + 1) * ε = δ0 / 2 := by
      rw [hεdef]; field_simp
    linarith
  · have hCN : C / N < η := by
      rw [div_lt_iff₀ hNR]
      have := (div_lt_iff₀ hη).mp hN3
      linarith
    have : mass X + ∑ j ∈ Finset.range k, min ρ (mass X + (j + 1) * mass E) - C / N ≤
        mass (fun q => Metric.cthickening (((k : ℝ) + 2) * n / N + (2 * k + 1) * ε)
          (fiter X E k q)) := hfin
    linarith

end Leanify.Exit3
end
end
