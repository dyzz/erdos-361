module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Leanify.ScalarR4.WordData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Monotone
public import Leanify.ScalarR4.Source
public import Leanify.ScalarR4.Aff

@[expose] public section


/-! merged module `Leanify.ScalarR4.WordCheck` (cj_cluster): `Leanify.ScalarR4.Per`, `Leanify.ScalarR4.Canon`, `Leanify.ScalarR4.Profile`, `Leanify.ScalarR4.Line`, `Leanify.ScalarR4.WordSem`, `Leanify.ScalarR4.WordCheck` -/

section
-- from `Leanify.ScalarR4.Per`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace Leanify.ScalarR4

/-- `S + hℤ`. -/
def perSet (h : ℝ) (S : Set ℝ) : Set ℝ := {x | ∃ t : ℤ, x - t * h ∈ S}

/-- `|(S + hℤ) ∩ [0,h)|`. -/
def per (h : ℝ) (S : Set ℝ) : ℝ := (volume (perSet h S ∩ Ico 0 h)).toReal

variable {h : ℝ}

theorem perSet_mono {S S' : Set ℝ} (hS : S ⊆ S') : perSet h S ⊆ perSet h S' :=
  fun _ ⟨t, ht⟩ => ⟨t, hS ht⟩

theorem subset_perSet (S : Set ℝ) : S ⊆ perSet h S := fun x hx => ⟨0, by simpa using hx⟩

theorem add_mem_perSet_iff (S : Set ℝ) (x : ℝ) (t : ℤ) :
    x + t * h ∈ perSet h S ↔ x ∈ perSet h S := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s - t, by have : x - ((s - t : ℤ) : ℝ) * h = x + t * h - s * h := by push_cast; ring
                     rw [this]; exact hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s + t, by have : x + t * h - ((s + t : ℤ) : ℝ) * h = x - s * h := by push_cast; ring
                     rw [this]; exact hs⟩

theorem perSet_eq_iUnion (S : Set ℝ) :
    perSet h S = ⋃ t : ℤ, (fun x => x - t * h) ⁻¹' S := by
  ext x; simp [perSet]

theorem measurableSet_perSet {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (perSet h S) := by
  rw [perSet_eq_iUnion]
  exact MeasurableSet.iUnion fun t => (measurable_id.sub_const _) hS

theorem vol_window_ne_top (U : Set ℝ) : volume (U ∩ Ico 0 h) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)


theorem per_mono {S S' : Set ℝ} (hS : S ⊆ S') : per h S ≤ per h S' :=
  ENNReal.toReal_mono (vol_window_ne_top _) (measure_mono (inter_subset_inter_left _ (perSet_mono hS)))

theorem per_le (hh : 0 ≤ h) (S : Set ℝ) : per h S ≤ h := by
  unfold per
  have := ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (measure_mono (μ := volume) (inter_subset_right : perSet h S ∩ Ico 0 h ⊆ Ico 0 h))
  rwa [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hh] at this

/-- `per` is subadditive. -/
theorem per_union_le (S S' : Set ℝ) : per h (S ∪ S') ≤ per h S + per h S' := by
  unfold per
  have hsub : perSet h (S ∪ S') ∩ Ico 0 h ⊆ (perSet h S ∩ Ico 0 h) ∪ (perSet h S' ∩ Ico 0 h) := by
    rintro x ⟨⟨t, ht⟩, hx⟩
    rcases ht with ht | ht
    · exact Or.inl ⟨⟨t, ht⟩, hx⟩
    · exact Or.inr ⟨⟨t, ht⟩, hx⟩
  have := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨vol_window_ne_top _, vol_window_ne_top _⟩) this
  rwa [ENNReal.toReal_add (vol_window_ne_top _) (vol_window_ne_top _)] at this

/-- `per S ≤ |S|` for measurable `S`. -/
theorem per_le_vol (hh : 0 < h) {S : Set ℝ} (hS : MeasurableSet S) :
    volume (perSet h S ∩ Ico 0 h) ≤ volume S := by
  have hsub : perSet h S ∩ Ico 0 h ⊆
      ⋃ t : ℤ, (fun x => x - t * h) ⁻¹' (S ∩ Ico (-(t * h)) (-(t * h) + h)) := by
    rintro x ⟨⟨t, ht⟩, hx0, hx1⟩
    exact mem_iUnion.mpr ⟨t, ht, by simp only [mem_Ico]; constructor <;> linarith⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have heq : ∀ t : ℤ, volume ((fun x => x - t * h) ⁻¹' (S ∩ Ico (-(t * h)) (-(t * h) + h))) =
      volume (S ∩ Ico (-(t * h)) (-(t * h) + h)) := fun t => measure_preimage_add_right _ _ _
  simp_rw [heq]
  rw [← measure_iUnion]
  · exact measure_mono (iUnion_subset fun _ => inter_subset_left)
  · intro t u htu
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro x ⟨-, hx0, hx1⟩ ⟨-, hy0, hy1⟩
    rcases lt_or_gt_of_ne htu with h1 | h1
    · have : (t : ℝ) + 1 ≤ u := by exact_mod_cast h1
      nlinarith
    · have : (u : ℝ) + 1 ≤ t := by exact_mod_cast h1
      nlinarith
  · exact fun t => hS.inter measurableSet_Ico

/-- `per S - per S' ≤ |S \ S'|`. -/
theorem per_sub_le (hh : 0 < h) {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hfin : volume S ≠ ⊤) :
    per h S ≤ per h S' + (volume (S \ S')).toReal := by
  have h1 : per h S ≤ per h (S' ∪ (S \ S')) := per_mono (by intro x hx; by_cases h : x ∈ S' <;> simp [*])
  have h2 := per_union_le (h := h) S' (S \ S')
  have h3 := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset))
    (per_le_vol hh (hS.diff hS'))
  unfold per at *
  linarith

/-! ### Periodic windows -/

theorem vol_window_eq {U : Set ℝ} (hU : MeasurableSet U) (hper : ∀ x, x + h ∈ U ↔ x ∈ U)
    (hh : 0 < h) (w : ℝ) :
    (volume (U ∩ Ioc w (w + h))).toReal = (volume (U ∩ Ioc 0 h)).toReal := by
  set f : ℝ → ℝ := U.indicator (fun _ => (1 : ℝ)) with hf
  have hfp : Function.Periodic f h := by
    intro x; by_cases hx : x ∈ U <;> simp [hf, Set.indicator, hx, hper x]
  have key := hfp.intervalIntegral_add_eq w 0
  rw [zero_add, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le hh.le] at key
  have e : ∀ a b : ℝ, ∫ x in Ioc a b, f x = (volume (U ∩ Ioc a b)).toReal := by
    intro a b
    rw [hf, integral_indicator_const _ hU, Measure.real, Measure.restrict_apply hU, smul_eq_mul,
      mul_one]
  rw [e, e] at key
  exact key

theorem vol_Ico_eq_Ioc (U : Set ℝ) (a b : ℝ) : volume (U ∩ Ico a b) = volume (U ∩ Ioc a b) :=
  measure_congr (ae_eq_set_inter (Filter.Eventually.of_forall fun _ => Iff.rfl) Ico_ae_eq_Ioc)

/-- `per` of a periodic set equals the mass in any window `(w, w+h]`. -/
theorem per_eq_window {S : Set ℝ} (hS : MeasurableSet S) (hh : 0 < h) (w : ℝ) :
    per h S = (volume (perSet h S ∩ Ioc w (w + h))).toReal := by
  unfold per
  rw [vol_Ico_eq_Ioc, vol_window_eq (measurableSet_perSet hS) _ hh w]
  intro x
  have := add_mem_perSet_iff (h := h) S x 1
  simpa using this

/-! ### Closedness -/

theorem perSet_eq_preimage (hh : 0 < h) (S : Set ℝ) :
    perSet h S = (fun x : ℝ => (x : AddCircle h)) ⁻¹' ((fun x : ℝ => (x : AddCircle h)) '' S) := by
  ext x
  simp only [perSet, mem_setOf_eq, mem_preimage, mem_image]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨_, ht, ?_⟩
    rw [QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨t, by simp [zsmul_eq_mul]⟩
  · rintro ⟨s, hs, hsx⟩
    rw [QuotientAddGroup.eq] at hsx
    obtain ⟨t, ht⟩ := AddSubgroup.mem_zmultiples_iff.mp hsx
    refine ⟨t, ?_⟩
    rw [zsmul_eq_mul] at ht
    have : x - t * h = s := by linarith
    rw [this]; exact hs

theorem isClosed_perSet (hh : 0 < h) {K : Set ℝ} (hK : IsCompact K) : IsClosed (perSet h K) := by
  haveI : Fact (0 < h) := ⟨hh⟩
  rw [perSet_eq_preimage hh]
  have hc : Continuous (fun x : ℝ => (x : AddCircle h)) := continuous_quotient_mk'
  have himg : IsClosed ((fun x : ℝ => (x : AddCircle h)) '' K : Set (AddCircle h)) :=
    (hK.image hc).isClosed
  exact himg.preimage hc

/-- A compact set with full projection fills the line. -/
theorem perSet_eq_univ_of_full (hh : 0 < h) {K : Set ℝ} (hK : IsCompact K) (hfull : h ≤ per h K)
    (x : ℝ) : x ∈ perSet h K := by
  by_contra hx
  set t := ⌊x / h⌋ with ht
  set x' := x - t * h with hx'
  have hx'1 : 0 ≤ x' := by
    have := Int.floor_le (x / h)
    rw [hx']; rw [le_div_iff₀ hh] at this; linarith
  have hx'2 : x' < h := by
    have := Int.lt_floor_add_one (x / h)
    rw [hx']; rw [div_lt_iff₀ hh] at this; linarith
  have hnot : x' ∉ perSet h K := by
    intro hm; apply hx
    have := (add_mem_perSet_iff K x' t).mpr hm
    rwa [hx', sub_add_cancel] at this
  have hopen : IsOpen (perSet h K)ᶜ := (isClosed_perSet hh hK).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x' hnot
  set η := min (ε / 2) (h - x') with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hdisj : Disjoint (perSet h K ∩ Ico 0 h) (Ioo x' (x' + η)) := by
    rw [Set.disjoint_left]
    rintro y ⟨hy, -⟩ ⟨hy1, hy2⟩
    have : y ∈ ball x' ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left (ε / 2) (h - x')]
    exact hball this hy
  have hsub : (perSet h K ∩ Ico 0 h) ∪ Ioo x' (x' + η) ⊆ Ico 0 h := by
    rintro y (⟨-, hy⟩ | ⟨hy1, hy2⟩)
    · exact hy
    · exact ⟨by linarith, by linarith [min_le_right (ε / 2) (h - x')]⟩
  have hm := measure_mono (μ := volume) hsub
  rw [measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ico] at hm
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_add (vol_window_ne_top _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)] at this
  unfold per at hfull
  linarith

/-! ### Residue grids -/

/-- Grid cell index. -/
def cidx (N : ℕ) (h x : ℝ) : ℤ := ⌊(N : ℝ) * x / h⌋

open Classical in
/-- Residues mod `N` of the grid cells meeting `S`. -/
def resid (N : ℕ) [NeZero N] (h : ℝ) (S : Set ℝ) : Finset (ZMod N) :=
  Finset.univ.filter (fun k => ∃ x ∈ S, ((cidx N h x : ℤ) : ZMod N) = k)

/-- The grid cell `[jh/N, (j+1)h/N)`. -/
def cell (N : ℕ) (h : ℝ) (j : ℤ) : Set ℝ := Ico (j * h / N) ((j + 1) * h / N)

theorem mem_cell_cidx {N : ℕ} (hN : 0 < N) (hh : 0 < h) (x : ℝ) : x ∈ cell N h (cidx N h x) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Int.floor_le ((N : ℝ) * x / h)
  have h2 := Int.lt_floor_add_one ((N : ℝ) * x / h)
  unfold cell cidx
  constructor
  · rw [div_le_iff₀ hNr]; rw [le_div_iff₀ hh] at h1; linarith
  · rw [lt_div_iff₀ hNr]; rw [div_lt_iff₀ hh] at h2; linarith

theorem vol_cell {N : ℕ} (hN : 0 < N) (hh : 0 < h) (j : ℤ) :
    volume (cell N h j) = ENNReal.ofReal (h / N) := by
  rw [cell, Real.volume_Ico]; congr 1; ring

theorem cell_disjoint {N : ℕ} (hN : 0 < N) (hh : 0 < h) {j j' : ℤ} (hjj : j ≠ j') :
    Disjoint (cell N h j) (cell N h j') := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hjj with hl | hl
  · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hl
    have : (j + 1) * h / N ≤ j' * h / N := by
      apply div_le_div_of_nonneg_right _ hNr.le; nlinarith
    linarith
  · have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hl
    have : (j' + 1) * h / N ≤ j * h / N := by
      apply div_le_div_of_nonneg_right _ hNr.le; nlinarith
    linarith

theorem cidx_sub_mul {N : ℕ} (hN : 0 < N) (hh : 0 < h) (x : ℝ) (t : ℤ) :
    cidx N h (x - t * h) = cidx N h x - t * N := by
  unfold cidx
  have : (N : ℝ) * (x - t * h) / h = (N : ℝ) * x / h - ((t * N : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [this, Int.floor_sub_intCast]

theorem cast_val_eq {N : ℕ} [NeZero N] {j : ℤ} (h0 : 0 ≤ j) (h1 : j < N) :
    (((j : ZMod N).val : ℕ) : ℤ) = j := by
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 h1

/-- (G1) `per S ≤ (h/N)·#resid S`. -/
theorem per_le_card {N : ℕ} [NeZero N] (hh : 0 < h) (S : Set ℝ) :
    per h S ≤ h / N * (resid N h S).card := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : perSet h S ∩ Ico 0 h ⊆ ⋃ k ∈ resid N h S, cell N h ((k.val : ℕ) : ℤ) := by
    rintro x ⟨⟨t, ht⟩, hx0, hx1⟩
    set j := cidx N h x with hj
    have hj0 : 0 ≤ j := by
      apply Int.floor_nonneg.mpr; positivity
    have hj1 : j < N := by
      apply Int.floor_lt.mpr; push_cast
      rw [div_lt_iff₀ hh]; nlinarith
    refine mem_iUnion₂.mpr ⟨(j : ZMod N), ?_, ?_⟩
    · simp only [resid, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨_, ht, ?_⟩
      rw [cidx_sub_mul hN hh, ← hj]; push_cast; simp
    · rw [cast_val_eq hj0 hj1]; exact mem_cell_cidx hN hh x
  have hm := (measure_mono (μ := volume) hsub).trans (measure_biUnion_finset_le _ _)
  simp only [vol_cell hN hh, Finset.sum_const, nsmul_eq_mul] at hm
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  unfold per; linarith

/-- (G2) `(h/N)·#resid S ≤ per (cthickening (h/N) S)`. -/
theorem card_le_per {N : ℕ} [NeZero N] (hh : 0 < h) (S : Set ℝ) :
    h / N * (resid N h S).card ≤ per h (cthickening (h / N) S) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : (⋃ k ∈ resid N h S, cell N h ((k.val : ℕ) : ℤ)) ⊆
      perSet h (cthickening (h / N) S) ∩ Ico 0 h := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    simp only [resid, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨s, hs, hsk⟩ := hk
    have hkv : (k.val : ℝ) < N := by exact_mod_cast ZMod.val_lt k
    obtain ⟨xl, xr⟩ := hxk
    push_cast at xl xr
    refine ⟨?_, ?_, ?_⟩
    · -- shift into the cell of `s`
      set j := cidx N h s
      have hdvd : (N : ℤ) ∣ j - (k.val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hsk]; simp
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨-t, ?_⟩
      apply Metric.mem_cthickening_of_dist_le _ s _ _ hs
      have hsc := mem_cell_cidx hN hh s
      obtain ⟨sl, sr⟩ := hsc
      have hjeq : (j : ℝ) = k.val + N * t := by
        have : j = (k.val : ℤ) + N * t := by linarith
        rw [this]; push_cast; ring
      rw [hjeq] at sl sr
      have e1 : ((k.val : ℝ) + N * t) * h / N = k.val * h / N + t * h := by
        rw [add_mul, add_div, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hNr.ne']
      have e2 : ((k.val : ℝ) + N * t + 1) * h / N = (k.val + 1) * h / N + t * h := by
        rw [show ((k.val : ℝ) + N * t + 1) * h / N = ((k.val : ℝ) + 1) * h / N + N * (t * h) / N
          by ring, mul_div_cancel_left₀ _ hNr.ne']
      rw [e1] at sl; rw [e2] at sr
      rw [Real.dist_eq, abs_le]; push_cast
      have e3 : (k.val + 1 : ℝ) * h / N = k.val * h / N + h / N := by ring
      constructor <;> nlinarith
    · have : (0 : ℝ) ≤ k.val * h / N := by positivity
      linarith
    · have : ((k.val : ℝ) + 1) * h / N ≤ h := by
        rw [div_le_iff₀ hNr]
        have : (k.val : ℝ) + 1 ≤ N := by
          have := ZMod.val_lt k; exact_mod_cast this
        nlinarith
      linarith
  have hdisj : (↑(resid N h S) : Set (ZMod N)).PairwiseDisjoint
      (fun k => cell N h ((k.val : ℕ) : ℤ)) := by
    intro k _ k' _ hkk
    apply cell_disjoint hN hh
    intro he; apply hkk
    exact ZMod.val_injective N (by exact_mod_cast he)
  have hm := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj (fun k _ => measurableSet_Ico)] at hm
  simp only [vol_cell hN hh, Finset.sum_const, nsmul_eq_mul] at hm
  have := ENNReal.toReal_mono (vol_window_ne_top _) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  unfold per; linarith

/-- (G3) Residues of a sum land in the residues of a thickened sumset. -/
theorem resid_add_subset {N : ℕ} [NeZero N] (hh : 0 < h) (A B : Set ℝ) :
    resid N h A + resid N h B ⊆ resid N h (cthickening (2 * h / N) (A + B)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
  simp only [resid, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  set y : ℝ := ((cidx N h a + cidx N h b : ℤ) : ℝ) * h / N with hy
  refine ⟨y, ?_, ?_⟩
  · apply Metric.mem_cthickening_of_dist_le _ (a + b) _ _ (Set.add_mem_add ha hb)
    obtain ⟨al, ar⟩ := mem_cell_cidx hN hh a
    obtain ⟨bl, br⟩ := mem_cell_cidx hN hh b
    rw [Real.dist_eq, abs_le, hy]; push_cast
    have e1 : ((cidx N h a : ℝ) + 1) * h / N = (cidx N h a) * h / N + h / N := by ring
    have e2 : ((cidx N h b : ℝ) + 1) * h / N = (cidx N h b) * h / N + h / N := by ring
    have e3 : ((cidx N h a : ℝ) + cidx N h b) * h / N =
        (cidx N h a) * h / N + (cidx N h b) * h / N := by ring
    have e4 : 2 * h / N = h / N + h / N := by ring
    constructor <;> linarith
  · have : cidx N h y = cidx N h a + cidx N h b := by
      unfold cidx
      rw [hy]
      have : (N : ℝ) * (((cidx N h a + cidx N h b : ℤ) : ℝ) * h / N) / h =
          ((cidx N h a + cidx N h b : ℤ) : ℝ) := by field_simp
      rw [this, Int.floor_intCast]; rfl
    rw [this]; push_cast; rfl

theorem resid_nonempty {N : ℕ} [NeZero N] {S : Set ℝ} (hS : S.Nonempty) :
    (resid N h S).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨_, by simp only [resid, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x, hx, rfl⟩⟩

/-- Grid Raikov–Macbeath at a prime level `N`. -/
theorem rm_grid {N : ℕ} (hNp : N.Prime) (hh : 0 < h) {A B : Set ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    haveI : NeZero N := ⟨hNp.ne_zero⟩
    min h (per h A + per h B - h / N) ≤ per h (cthickening (3 * h / N) (A + B)) := by
  haveI : NeZero N := ⟨hNp.ne_zero⟩
  have hN : 0 < N := hNp.pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcd := ZMod.cauchy_davenport hNp (resid_nonempty (h := h) hA) (resid_nonempty (h := h) hB)
  have hsub := Finset.card_le_card (resid_add_subset (N := N) hh A B)
  have hA1 := per_le_card (N := N) hh A
  have hB1 := per_le_card (N := N) hh B
  have hC := card_le_per (N := N) hh (cthickening (2 * h / N) (A + B))
  have hcth : cthickening (h / N) (cthickening (2 * h / N) (A + B)) ⊆
      cthickening (3 * h / N) (A + B) := by
    have := cthickening_cthickening_subset (ε := h / N) (δ := 2 * h / N)
      (by positivity) (by positivity) (A + B)
    rwa [show h / N + 2 * h / N = 3 * h / N by ring] at this
  have hmono := per_mono (h := h) hcth
  -- real arithmetic
  have hcard1 : 1 ≤ (resid N h A).card := (resid_nonempty hA).card_pos
  have hcdR : min (N : ℝ) (((resid N h A).card + (resid N h B).card - 1 : ℕ) : ℝ) ≤
      ((resid N h A + resid N h B).card : ℝ) := by exact_mod_cast hcd
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcdR
  have hsubR : ((resid N h A + resid N h B).card : ℝ) ≤
      (resid N h (cthickening (2 * h / N) (A + B))).card := by exact_mod_cast hsub
  have hpos : (0 : ℝ) < h / N := by positivity
  have key : min h (h / N * (resid N h A).card + h / N * (resid N h B).card - h / N) ≤
      h / N * ((resid N h A + resid N h B).card) := by
    have e : min h (h / N * (resid N h A).card + h / N * (resid N h B).card - h / N) =
        h / N * min (N : ℝ) ((resid N h A).card + (resid N h B).card - 1) := by
      rw [mul_min_of_nonneg _ _ hpos.le]
      congr 1
      · field_simp
      · ring
    rw [e]; exact mul_le_mul_of_nonneg_left hcdR hpos.le
  calc min h (per h A + per h B - h / N)
      ≤ min h (h / N * (resid N h A).card + h / N * (resid N h B).card - h / N) :=
        min_le_min le_rfl (by linarith)
    _ ≤ h / N * ((resid N h A + resid N h B).card) := key
    _ ≤ h / N * (resid N h (cthickening (2 * h / N) (A + B))).card :=
        mul_le_mul_of_nonneg_left hsubR hpos.le
    _ ≤ per h (cthickening (h / N) (cthickening (2 * h / N) (A + B))) := hC
    _ ≤ per h (cthickening (3 * h / N) (A + B)) := hmono

/-! ### The thickening limit -/

theorem perSet_cthickening_subset (hh : 0 < h) (δ : ℝ) (K : Set ℝ) :
    perSet h (cthickening δ K) ⊆ cthickening δ (perSet h K) := by
  rintro x ⟨t, ht⟩
  rw [mem_cthickening_iff] at ht ⊢
  refine le_trans ?_ ht
  apply Metric.le_infEDist.mpr
  intro y hy
  have hmem : y + t * h ∈ perSet h K := ⟨t, by simpa using hy⟩
  refine (Metric.infEDist_le_edist_of_mem hmem).trans (le_of_eq ?_)
  rw [edist_dist, edist_dist]; congr 1
  rw [Real.dist_eq, Real.dist_eq]; congr 1; ring

theorem per_cthickening_lim (hh : 0 < h) {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, per h (cthickening δ K) ≤ per h K + ε := by
  set μ := volume.restrict (Ico (0 : ℝ) h)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hcl := isClosed_perSet hh hK
  have hT := tendsto_measure_cthickening_of_isClosed (μ := μ) ⟨1, one_pos, measure_ne_top _ _⟩ hcl
  have hlt : μ (perSet h K) < μ (perSet h K) + ENNReal.ofReal ε :=
    ENNReal.lt_add_right (measure_ne_top _ _) (by simpa using hε)
  have hev := hT (Iio_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ / 2, by linarith, ?_⟩
  have hin : δ / 2 ∈ ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hm : μ (cthickening (δ / 2) (perSet h K)) < μ (perSet h K) + ENNReal.ofReal ε := hball hin
  have h1 : volume (perSet h (cthickening (δ / 2) K) ∩ Ico 0 h) ≤
      μ (cthickening (δ / 2) (perSet h K)) := by
    rw [Measure.restrict_apply' measurableSet_Ico]
    exact measure_mono (inter_subset_inter_left _ (perSet_cthickening_subset hh _ K))
  have h2 : μ (perSet h K) = volume (perSet h K ∩ Ico 0 h) := by
    rw [Measure.restrict_apply' measurableSet_Ico]
  have h3 := (h1.trans hm.le)
  rw [h2] at h3
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨vol_window_ne_top _, ENNReal.ofReal_ne_top⟩) h3
  rw [ENNReal.toReal_add (vol_window_ne_top _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at this
  exact this

/-- **Circle Raikov–Macbeath.** -/
theorem per_add_ge (hh : 0 < h) {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) :
    min h (per h A + per h B) ≤ per h (A + B) := by
  have hAB : IsCompact (A + B) := hA.add hB
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hlim⟩ := per_cthickening_lim hh hAB (half_pos hε)
  obtain ⟨N, hNbig, hNp⟩ := Nat.exists_infinite_primes (⌈3 * h / δ + 2 * h / ε⌉₊ + 1)
  have hNr : (3 * h / δ + 2 * h / ε) < N := by
    have := Nat.le_ceil (3 * h / δ + 2 * h / ε)
    have : (⌈3 * h / δ + 2 * h / ε⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hNbig
    linarith
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hNr
  have h3 : 3 * h / N ≤ δ := by
    rw [div_le_iff₀ hN0]
    have : 3 * h / δ < N := by have : 0 ≤ 2 * h / ε := by positivity
                               linarith
    rw [div_lt_iff₀ hδ] at this; linarith
  have h4 : h / N ≤ ε / 2 := by
    rw [div_le_iff₀ hN0]
    have : 2 * h / ε < N := by have : 0 ≤ 3 * h / δ := by positivity
                               linarith
    rw [div_lt_iff₀ hε] at this; linarith
  have hg := rm_grid hNp hh hA0 hB0
  have hm := per_mono (h := h) (cthickening_mono h3 (A + B))
  have : min h (per h A + per h B) - ε / 2 ≤ min h (per h A + per h B - h / N) := by
    rcases le_total h (per h A + per h B - h / N) with h5 | h5
    · rw [min_eq_left h5]; linarith [min_le_left h (per h A + per h B)]
    · rw [min_eq_right h5]; linarith [min_le_right h (per h A + per h B)]
  linarith

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.Canon`
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace Leanify.ScalarR4
open CoreJiaR7 Erdos361.W0Contract

/-- A closed additive monoid in `[0,∞)`. -/
structure Mon (M : Set ℝ) : Prop where
  closed : IsClosed M
  nonneg : ∀ t ∈ M, 0 ≤ t
  zero : (0 : ℝ) ∈ M
  add : ∀ s ∈ M, ∀ t ∈ M, s + t ∈ M

/-- The safe set `J = M \ (1 - M)`. -/
def Jset (M : Set ℝ) : Set ℝ := {t | t ∈ M ∧ 1 - t ∉ M}

/-- A normalized source with essential safe root `τ` and exact conductor `c = 1 - τ`. -/
structure Canon (M : Set ℝ) (τ : ℝ) : Prop extends Mon M where
  τpos : 0 < τ
  τlt : τ < 1 / 2
  τmem : τ ∈ M
  birth : volume (Jset M ∩ Icc 0 τ) = 0
  ray : ∀ x, 1 - τ ≤ x → x ∈ M
  exact : ∀ w, w < 1 - τ → ∃ u, w ≤ u ∧ u < 1 - τ ∧ u ∉ M
  /-- `τ` is the essential safe birth: every right neighbourhood carries safe mass. -/
  pos : ∀ s, τ < s → 0 < volume (Jset M ∩ Icc τ s)

section Mon
variable {M : Set ℝ} (hM : Mon M)
include hM

theorem Mon.nsmul_mem {x : ℝ} (hx : x ∈ M) (n : ℕ) : (n : ℝ) * x ∈ M := by
  induction n with
  | zero => simpa using hM.zero
  | succ n ih => have := hM.add _ ih _ hx; convert this using 1; push_cast; ring


theorem Jset_subset : Jset M ⊆ M := fun _ h => h.1

theorem Jset_add {s t : ℝ} (hs : s ∈ Jset M) (ht : t ∈ M) : s + t ∈ Jset M := by
  refine ⟨hM.add _ hs.1 _ ht, fun hc => hs.2 ?_⟩
  have := hM.add _ ht _ hc
  rwa [show t + (1 - (s + t)) = 1 - s by ring] at this

theorem one_not_mem_Jset : (1 : ℝ) ∉ Jset M := fun h => h.2 (by simpa using hM.zero)

theorem measurableSet_Jset : MeasurableSet (Jset M) := by
  have : Jset M = M ∩ ((fun t => 1 - t) ⁻¹' M)ᶜ := by ext t; simp [Jset]
  rw [this]
  exact hM.closed.measurableSet.inter
    ((hM.closed.preimage (continuous_const.sub continuous_id)).measurableSet.compl)

theorem Mon.measurableSet : MeasurableSet M := hM.closed.measurableSet

/-- Positive points accumulating at `0` force `M = [0,∞)`. -/
theorem Mon.dense (hsmall : ∀ ε > 0, ∃ m ∈ M, 0 < m ∧ m < ε) {x : ℝ} (hx : 0 ≤ x) : x ∈ M := by
  rw [← hM.closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm, hm0, hmε⟩ := hsmall ε hε
  refine ⟨(⌊x / m⌋₊ : ℝ) * m, hM.nsmul_mem hm _, ?_⟩
  have h1 := Nat.floor_le (div_nonneg hx hm0.le)
  have h2 := Nat.lt_floor_add_one (x / m)
  rw [le_div_iff₀ hm0] at h1
  rw [div_lt_iff₀ hm0] at h2
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end Mon

/-! ### The normalization -/

/-- `T` on a `Set ℝ` source. -/
def Tset (M : Set ℝ) (s : ℝ) : ℝ := intervalMass (Jset M) s

theorem Tset_cont (M : Set ℝ) : Continuous (Tset M) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · have h1 := intervalMass_lip (Jset M) hxy
    have h2 := intervalMass_mono (Jset M) hxy
    unfold Tset
    rw [abs_le]; constructor <;> linarith [abs_sub_comm x y, le_abs_self (y - x), abs_of_nonneg (sub_nonneg.mpr hxy)]
  · have h1 := intervalMass_lip (Jset M) hxy
    have h2 := intervalMass_mono (Jset M) hxy
    unfold Tset
    rw [abs_le]; constructor <;> linarith [abs_of_nonneg (sub_nonneg.mpr hxy)]

/-- The saturation `M ∪ [c,∞)`. -/
def sat (M : Set ℝ) (c : ℝ) : Set ℝ := M ∪ Ici c

theorem sat_mon {M : Set ℝ} (hM : Mon M) {c : ℝ} (hc : 0 < c) : Mon (sat M c) where
  closed := hM.closed.union isClosed_Ici
  nonneg := by
    rintro t (ht | ht)
    · exact hM.nonneg t ht
    · exact le_trans hc.le ht
  zero := Or.inl hM.zero
  add := by
    rintro s (hs | hs) t (ht | ht)
    · exact Or.inl (hM.add _ hs _ ht)
    · exact Or.inr (by have := hM.nonneg s hs; simp only [mem_Ici] at ht ⊢; linarith)
    · exact Or.inr (by have := hM.nonneg t ht; simp only [mem_Ici] at hs ⊢; linarith)
    · exact Or.inr (by simp only [mem_Ici] at hs ht ⊢; linarith)

/-- Unit-indexed sources are `Set ℝ` monoids. -/
theorem mon_of_rel {M0 : Unit → Set ℝ} (hM : RelSource M0) : Mon (M0 ()) where
  closed := hM.closed ()
  nonneg := hM.nonneg ()
  zero := hM.origin
  add := fun s hs t ht => by have := hM.additive () () s t hs ht; exact this


/-- **Normalization.** -/
theorem normalize {M : Set ℝ} (hM : Mon M) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2)
    (hT : 0 < Tset M d) :
    ∃ τ, Canon (sat M (1 - τ)) τ ∧ τ < d ∧
      intervalMass (sat M (1 - τ)) d = intervalMass M d ∧
      Tset (sat M (1 - τ)) d = Tset M d := by
  set Z := {s | s ≤ d ∧ Tset M s = 0} with hZ
  have hZne : (0 : ℝ) ∈ Z := by
    refine ⟨hd0.le, ?_⟩
    unfold Tset intervalMass
    have : Jset M ∩ Icc 0 0 ⊆ {0} := by rintro x ⟨-, h1, h2⟩; exact le_antisymm h2 h1
    have := measure_mono (μ := volume) this
    rw [Real.volume_singleton, nonpos_iff_eq_zero] at this
    rw [this]; rfl
  have hZbdd : BddAbove Z := ⟨d, fun s hs => hs.1⟩
  set τ := sSup Z with hτ
  have hτd : τ ≤ d := csSup_le ⟨0, hZne⟩ (fun s hs => hs.1)
  have hτ0 : 0 ≤ τ := le_csSup hZbdd hZne
  have hZcl : IsClosed Z := isClosed_le continuous_id continuous_const |>.inter
    (isClosed_eq (Tset_cont M) continuous_const)
  have hτZ : τ ∈ Z := hZcl.csSup_mem ⟨0, hZne⟩ hZbdd
  have hTτ : Tset M τ = 0 := hτZ.2
  have hτltd : τ < d := lt_of_le_of_ne hτd (by intro h; rw [h] at hTτ; linarith)
  -- safe points right after `τ`
  have hacc : ∀ ε > 0, τ + ε ≤ d → ∃ j ∈ Jset M, τ < j ∧ j ≤ τ + ε := by
    intro ε hε hεd
    have hpos : 0 < Tset M (τ + ε) := by
      rcases (intervalMass_nonneg (Jset M) (τ + ε)).lt_or_eq with h | h
      · exact h
      · exfalso
        have : τ + ε ∈ Z := ⟨hεd, h.symm⟩
        have := le_csSup hZbdd this
        linarith
    exact exists_mem_of_lt (Jset M) (by unfold Tset at hTτ hpos; rw [hTτ]; exact hpos)
  have hacc' : ∀ ε > 0, ∃ j ∈ Jset M, τ < j ∧ j ≤ τ + ε ∧ j ≤ d := by
    intro ε hε
    obtain ⟨j, hj, h1, h2⟩ := hacc (min ε (d - τ)) (lt_min hε (by linarith))
      (by linarith [min_le_right ε (d - τ)])
    exact ⟨j, hj, h1, by linarith [min_le_left ε (d - τ)], by linarith [min_le_right ε (d - τ)]⟩
  -- `τ ∈ M`
  have hτM : τ ∈ M := by
    rw [← hM.closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨j, hj, h1, h2, -⟩ := hacc' (ε / 2) (by linarith)
    exact ⟨j, hj.1, by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith⟩
  -- `τ > 0`
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hsmall : ∀ ε > 0, ∃ m ∈ M, 0 < m ∧ m < ε := by
        intro ε hε
        obtain ⟨j, hj, h1, h2, -⟩ := hacc' (ε / 2) (by linarith)
        exact ⟨j, hj.1, by rw [← h] at h1; exact h1, by rw [← h] at h2; linarith⟩
      obtain ⟨j, hj, h1, -, h3⟩ := hacc' 1 one_pos
      exact hj.2 (hM.dense hsmall (by linarith))
  set c := 1 - τ with hc
  have hcd : d < c := by linarith
  have hMs := sat_mon hM (c := c) (by linarith)
  -- low agreement
  have hlow : ∀ t, t < c → (t ∈ sat M c ↔ t ∈ M) := by
    intro t ht; constructor
    · rintro (h | h)
      · exact h
      · exact absurd (mem_Ici.mp h) (not_le.mpr ht)
    · exact Or.inl
  have hJsub : ∀ t, t < c → t ∈ Jset (sat M c) → t ∈ Jset M := by
    intro t ht ⟨h1, h2⟩
    exact ⟨(hlow t ht).mp h1, fun h => h2 (Or.inl h)⟩
  have hJsup : ∀ t, τ < t → t < c → t ∈ Jset M → t ∈ Jset (sat M c) := by
    intro t h1 h2 ⟨h3, h4⟩
    exact ⟨Or.inl h3, fun h => h4 ((hlow _ (by linarith)).mp h)⟩
  have hTτ' : volume (Jset M ∩ Icc 0 τ) = 0 := by
    have hfin : volume (Jset M ∩ Icc 0 τ) ≠ ⊤ := vol_inter_Icc_ne_top _ _
    have : (volume (Jset M ∩ Icc 0 τ)).toReal = 0 := hTτ
    rcases (ENNReal.toReal_eq_zero_iff _).mp this with h | h
    · exact h
    · exact absurd h hfin
  refine ⟨τ, ?_, hτltd, ?_, ?_⟩
  · refine ⟨hMs, hτpos, by linarith, Or.inl hτM, ?_, fun x hx => Or.inr hx, ?_, ?_⟩
    · apply le_antisymm _ (zero_le)
      rw [← hTτ']
      exact measure_mono (fun t ⟨ht, h1, h2⟩ => ⟨hJsub t (by linarith) ht, h1, h2⟩)
    · intro w hw
      obtain ⟨j, hj, h1, h2, -⟩ := hacc' (min (c - w) 1 / 2) (by
        have : 0 < min (c - w) 1 := lt_min (by linarith) one_pos
        linarith)
      refine ⟨1 - j, ?_, by linarith, ?_⟩
      · have : min (c - w) 1 / 2 ≤ (c - w) := by
          have := min_le_left (c - w) 1
          have : 0 < min (c - w) 1 := lt_min (by linarith) one_pos
          linarith
        linarith
      · intro hm
        exact hj.2 ((hlow _ (by linarith)).mp hm)
    · intro s hs
      set e := min s d - τ with he
      have he0 : 0 < e := by rw [he]; exact sub_pos.mpr (lt_min hs hτltd)
      have hes : τ + e ≤ s := by rw [he]; linarith [min_le_left s d]
      have hed : τ + e ≤ d := by rw [he]; linarith [min_le_right s d]
      have hpos : 0 < Tset M (τ + e) := by
        rcases (intervalMass_nonneg (Jset M) (τ + e)).lt_or_eq with h | h
        · exact h
        · exfalso
          have : τ + e ∈ Z := ⟨hed, h.symm⟩
          have := le_csSup hZbdd this
          linarith
      have hsub : Jset M ∩ Icc 0 (τ + e) ⊆ (Jset M ∩ Icc 0 τ) ∪ (Jset (sat M c) ∩ Icc τ s) := by
        rintro t ⟨ht, h1, h2⟩
        by_cases htτ : t ≤ τ
        · exact Or.inl ⟨ht, h1, htτ⟩
        · exact Or.inr ⟨hJsup t (lt_of_not_ge htτ) (by linarith) ht, (lt_of_not_ge htτ).le,
            by linarith⟩
      have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
      rw [hTτ', zero_add] at hm
      unfold Tset intervalMass at hpos
      exact lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp hpos).1 hm
  · unfold intervalMass
    congr 1
    congr 1
    ext t
    exact ⟨fun ⟨h, h1, h2⟩ => ⟨(hlow t (by linarith)).mp h, h1, h2⟩,
      fun ⟨h, h1, h2⟩ => ⟨Or.inl h, h1, h2⟩⟩
  · unfold Tset intervalMass
    congr 1
    apply le_antisymm
    · exact measure_mono (fun t ⟨ht, h1, h2⟩ => ⟨hJsub t (by linarith) ht, h1, h2⟩)
    · have hsub : Jset M ∩ Icc 0 d ⊆ (Jset M ∩ Icc 0 τ) ∪ (Jset (sat M c) ∩ Icc 0 d) := by
        rintro t ⟨ht, h1, h2⟩
        by_cases htτ : t ≤ τ
        · exact Or.inl ⟨ht, h1, htτ⟩
        · exact Or.inr ⟨hJsup t (lt_of_not_ge htτ) (by linarith) ht, h1, h2⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [hTτ', zero_add]

/-! ### Consequences inside a canonical source -/

section Canon
variable {M : Set ℝ} {τ : ℝ} (hC : Canon M τ)
include hC


/-- **Null conductor overlap** `|M ∩ (c - M)| = 0` (Steinhaus). -/
theorem Canon.overlap_null : volume {x | x ∈ M ∧ 1 - τ - x ∈ M} = 0 := by
  set A := {x | x ∈ M ∧ 1 - τ - x ∈ M} with hA
  have hAm : MeasurableSet A := by
    have : A = M ∩ (fun x => 1 - τ - x) ⁻¹' M := rfl
    rw [this]
    exact hC.closed.measurableSet.inter
      (hC.closed.preimage (continuous_const.sub continuous_id)).measurableSet
  by_contra hne
  have hpos : 0 < volume A := pos_iff_ne_zero.mpr hne
  have hnhds := Measure.sub_mem_nhds_zero_of_addHaar_pos volume A hAm hpos
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨u, hu1, hu2, hu3⟩ := hC.exact (1 - τ - ε / 2) (by linarith)
  apply hu3
  have hmem : u - (1 - τ) ∈ A - A := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)
  obtain ⟨x, hx, y, hy, hxy⟩ := hmem
  have := hC.add _ hx.1 _ hy.2
  rwa [show x + (1 - τ - y) = u by linarith] at this

/-- `τ + M ⊆ J` a.e.: the exceptional set lies in the null overlap. -/
theorem Canon.shift_exc_subset {y : ℝ} (hy : y ∈ M) (hny : τ + y ∉ Jset M) :
    y ∈ {x | x ∈ M ∧ 1 - τ - x ∈ M} := by
  refine ⟨hy, ?_⟩
  by_contra h
  exact hny ⟨hC.add _ hC.τmem _ hy, by rwa [show 1 - (τ + y) = 1 - τ - y by ring]⟩

/-- The least positive point `a`. -/
theorem Canon.exists_min : ∃ a ∈ M, 0 < a ∧ a ≤ τ ∧ ∀ m ∈ M, 0 < m → a ≤ m := by
  have hpos : ∃ ε > 0, ∀ m ∈ M, 0 < m → ε ≤ m := by
    by_contra hcon
    push Not at hcon
    have hsmall : ∀ ε > 0, ∃ m ∈ M, 0 < m ∧ m < ε := hcon
    obtain ⟨u, hu1, -, hu3⟩ := hC.exact 0 (by linarith [hC.τlt])
    exact hu3 (hC.toMon.dense hsmall hu1)
  obtain ⟨ε, hε, hεm⟩ := hpos
  set S := M ∩ Ici ε with hS
  have hSne : S.Nonempty := ⟨τ, hC.τmem, hεm τ hC.τmem hC.τpos⟩
  have hSbdd : BddBelow S := ⟨ε, fun x hx => hx.2⟩
  have hScl : IsClosed S := hC.closed.inter isClosed_Ici
  have hmem := hScl.csInf_mem hSne hSbdd
  refine ⟨sInf S, hmem.1, lt_of_lt_of_le hε hmem.2, csInf_le hSbdd ⟨hC.τmem, hεm τ hC.τmem hC.τpos⟩,
    fun m hm hm0 => csInf_le hSbdd ⟨hm, hεm m hm hm0⟩⟩

end Canon

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.Profile`
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace Leanify.ScalarR4

/-- `|X ∩ (s-h, s]|`. -/
def strip (X : Set ℝ) (h s : ℝ) : ℝ := (volume (X ∩ Ioc (s - h) s)).toReal

section Generic
variable {X : Set ℝ} {h : ℝ}

theorem strip_nonneg (s : ℝ) : 0 ≤ strip X h s := ENNReal.toReal_nonneg

/-- Membership from a periodized window. -/
theorem mem_of_perSet {S : Set ℝ} (hh : 0 < h) (hadd : ∀ x ∈ X, x + h ∈ X) {z : ℝ}
    (hS : S ⊆ X ∩ Icc 0 z) {u : ℝ} (hu : u ∈ perSet h S) (huz : z - h < u) : u ∈ X := by
  obtain ⟨t, ht⟩ := hu
  have h1 := (hS ht).2.2
  have ht0 : 0 ≤ t := by
    by_contra hneg
    have : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
    nlinarith
  have hx := (hS ht).1
  have key : ∀ n : ℕ, u - t * h + n * h ∈ X := by
    intro n; induction n with
    | zero => simpa using hx
    | succ n ih => have := hadd _ ih; convert this using 1; push_cast; ring
  have := key t.toNat
  rwa [show ((t.toNat : ℕ) : ℝ) = (t : ℝ) by exact_mod_cast Int.toNat_of_nonneg ht0,
    sub_add_cancel] at this

theorem strip_eq_per (hh : 0 < h) (hX : MeasurableSet X) (hX0 : ∀ x ∈ X, 0 ≤ x)
    (hadd : ∀ x ∈ X, x + h ∈ X) (s : ℝ) : strip X h s = per h (X ∩ Icc 0 s) := by
  rw [per_eq_window (hX.inter measurableSet_Icc) hh (s - h), sub_add_cancel]
  unfold strip
  congr 2
  ext u
  constructor
  · rintro ⟨hu, h1, h2⟩
    exact ⟨subset_perSet _ ⟨hu, hX0 u hu, h2⟩, h1, h2⟩
  · rintro ⟨hu, h1, h2⟩
    exact ⟨mem_of_perSet hh hadd subset_rfl hu h1, h1, h2⟩

variable (hh : 0 < h) (hX : MeasurableSet X) (hX0 : ∀ x ∈ X, 0 ≤ x) (hadd : ∀ x ∈ X, x + h ∈ X)
include hh hX hX0 hadd

theorem strip_mono {s s' : ℝ} (hs : s ≤ s') : strip X h s ≤ strip X h s' := by
  rw [strip_eq_per hh hX hX0 hadd, strip_eq_per hh hX hX0 hadd]
  exact per_mono (inter_subset_inter_right _ (Icc_subset_Icc le_rfl hs))

theorem strip_lip {s s' : ℝ} (hs : s ≤ s') : strip X h s' ≤ strip X h s + (s' - s) := by
  rw [strip_eq_per hh hX hX0 hadd, strip_eq_per hh hX hX0 hadd]
  have hsub : X ∩ Icc 0 s' ⊆ (X ∩ Icc 0 s) ∪ (X ∩ Ioc s s') := by
    rintro t ⟨ht, h1, h2⟩
    by_cases hts : t ≤ s
    · exact Or.inl ⟨ht, h1, hts⟩
    · exact Or.inr ⟨ht, lt_of_not_ge hts, h2⟩
  have h1 := (per_mono (h := h) hsub).trans (per_union_le _ _)
  have h2 := per_le_vol hh (hX.inter measurableSet_Ioc) (h := h) (S := X ∩ Ioc s s')
  have h3 := ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (h2.trans (measure_mono (μ := volume) inter_subset_right))
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at h3
  unfold per at h1 ⊢
  linarith

theorem strip_le_h (s : ℝ) : strip X h s ≤ h := by
  rw [strip_eq_per hh hX hX0 hadd]; exact per_le hh.le _

theorem strip_zero_le {s : ℝ} (hs : s ≤ 0) : strip X h s = 0 := by
  have : X ∩ Ioc (s - h) s ⊆ {0} := by
    rintro t ⟨ht, -, h2⟩
    exact le_antisymm (le_trans h2 hs) (hX0 t ht)
  unfold strip
  have := measure_mono (μ := volume) this
  rw [Real.volume_singleton, nonpos_iff_eq_zero] at this
  rw [this]; rfl

theorem strip_le_self {s : ℝ} (hs : 0 ≤ s) : strip X h s ≤ s := by
  have := strip_lip hh hX hX0 hadd hs
  rw [strip_zero_le hh hX hX0 hadd le_rfl] at this
  linarith

theorem strip_cont : Continuous (strip X h) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · have h1 := strip_lip hh hX hX0 hadd hxy
    have h2 := strip_mono hh hX hX0 hadd hxy
    rw [abs_le]; constructor <;> linarith [abs_of_nonpos (sub_nonpos.mpr hxy)]
  · have h1 := strip_lip hh hX hX0 hadd hxy
    have h2 := strip_mono hh hX hX0 hadd hxy
    rw [abs_le]; constructor <;> linarith [abs_of_nonneg (sub_nonneg.mpr hxy)]

end Generic

/-! ### Growth in a canonical source -/

theorem compact_prefix {X : Set ℝ} (hX : IsClosed X) (s : ℝ) : IsCompact (X ∩ Icc 0 s) :=
  isCompact_Icc.inter_left hX


section Growth
variable {M : Set ℝ} {τ : ℝ} (hC : Canon M τ) {h : ℝ} (hhM : h ∈ M) (hh : 0 < h)
include hC hhM hh

theorem Canon.addM : ∀ x ∈ M, x + h ∈ M := fun x hx => hC.add _ hx _ hhM
theorem Canon.addJ : ∀ x ∈ Jset M, x + h ∈ Jset M := fun x hx => Jset_add hC.toMon hx hhM
theorem Canon.J0 : ∀ x ∈ Jset M, 0 ≤ x := fun x hx => hC.nonneg x hx.1

theorem Canon.P_mono {s s' : ℝ} (hs : s ≤ s') : strip M h s ≤ strip M h s' :=
  strip_mono hh hC.toMon.measurableSet hC.nonneg (hC.addM hhM hh) hs
theorem Canon.P_lip {s s' : ℝ} (hs : s ≤ s') : strip M h s' ≤ strip M h s + (s' - s) :=
  strip_lip hh hC.toMon.measurableSet hC.nonneg (hC.addM hhM hh) hs
theorem Canon.Q_mono {s s' : ℝ} (hs : s ≤ s') : strip (Jset M) h s ≤ strip (Jset M) h s' :=
  strip_mono hh (measurableSet_Jset hC.toMon) (hC.J0 hhM hh) (hC.addJ hhM hh) hs
theorem Canon.Q_lip {s s' : ℝ} (hs : s ≤ s') :
    strip (Jset M) h s' ≤ strip (Jset M) h s + (s' - s) :=
  strip_lip hh (measurableSet_Jset hC.toMon) (hC.J0 hhM hh) (hC.addJ hhM hh) hs
theorem Canon.P_zero : strip M h 0 = 0 :=
  strip_zero_le hh hC.toMon.measurableSet hC.nonneg (hC.addM hhM hh) le_rfl
theorem Canon.Q_le_h (s : ℝ) : strip (Jset M) h s ≤ h :=
  strip_le_h hh (measurableSet_Jset hC.toMon) (hC.J0 hhM hh) (hC.addJ hhM hh) s
theorem Canon.P_le_h (s : ℝ) : strip M h s ≤ h :=
  strip_le_h hh hC.toMon.measurableSet hC.nonneg (hC.addM hhM hh) s

/-- Strict P-growth. -/
theorem Canon.P_growth_strict {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxyz : x + y ≤ z)
    (hz : z < 1 - τ + h) : strip M h x + strip M h y ≤ strip M h z := by
  have hMm := hC.toMon.measurableSet
  have hadd := hC.addM hhM hh
  rw [strip_eq_per hh hMm hC.nonneg hadd, strip_eq_per hh hMm hC.nonneg hadd,
    strip_eq_per hh hMm hC.nonneg hadd]
  set A := M ∩ Icc 0 x
  set B := M ∩ Icc 0 y
  have hA : IsCompact A := compact_prefix hC.closed x
  have hB : IsCompact B := compact_prefix hC.closed y
  have hA0 : A.Nonempty := ⟨0, hC.zero, le_rfl, hx⟩
  have hB0 : B.Nonempty := ⟨0, hC.zero, le_rfl, hy⟩
  have hAB : A + B ⊆ M ∩ Icc 0 z := by
    rintro _ ⟨s, ⟨hs, hs0, hs1⟩, t, ⟨ht, ht0, ht1⟩, rfl⟩
    exact ⟨hC.add _ hs _ ht, by linarith, by linarith⟩
  have hrm := per_add_ge hh hA hB hA0 hB0
  have hmono := per_mono (h := h) hAB
  have hlt : per h A + per h B < h := by
    by_contra hge
    push Not at hge
    have hfull : h ≤ per h (A + B) := by
      have := min_eq_left hge; rw [this] at hrm; exact hrm
    have hall := perSet_eq_univ_of_full hh (hA.add hB) hfull
    obtain ⟨u, hu1, hu2, hu3⟩ := hC.exact ((z - h + (1 - τ)) / 2) (by linarith)
    exact hu3 (mem_of_perSet hh hadd hAB (hall u) (by linarith))
  rw [min_eq_right hlt.le] at hrm
  linarith

/-- **P-growth.** -/
theorem Canon.P_growth {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxyz : x + y ≤ z)
    (hz : z ≤ 1 - τ + h) : strip M h x + strip M h y ≤ strip M h z := by
  rcases hz.lt_or_eq with hz | hz
  · exact hC.P_growth_strict hhM hh hx hy hxyz hz
  rcases hx.lt_or_eq with hx0 | hx0
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    set δ' := min δ x
    have hδ' : 0 < δ' := lt_min hδ hx0
    have h1 := hC.P_growth_strict hhM hh (x := x - δ') (y := y) (z := z - δ')
      (by linarith [min_le_right δ x]) hy (by linarith) (by linarith)
    have h2 := hC.P_lip hhM hh (s := x - δ') (s' := x) (by linarith)
    have h3 := hC.P_mono hhM hh (s := z - δ') (s' := z) (by linarith)
    linarith [min_le_left δ x]
  · rw [← hx0, hC.P_zero hhM hh, zero_add]
    exact hC.P_mono hhM hh (by linarith)

/-- Birth bridge: `P(y) ≤ Q(τ + y)` (`τ + M ⊆ J` a.e.). -/
theorem Canon.P_le_Q_shift (y : ℝ) : strip M h y ≤ strip (Jset M) h (τ + y) := by
  unfold strip
  have hO := hC.overlap_null
  have hsub : M ∩ Ioc (y - h) y ⊆ ((fun u => τ + u) ⁻¹' (Jset M ∩ Ioc (τ + y - h) (τ + y))) ∪
      {x | x ∈ M ∧ 1 - τ - x ∈ M} := by
    rintro u ⟨hu, h1, h2⟩
    by_cases hJ : τ + u ∈ Jset M
    · exact Or.inl ⟨hJ, by linarith, by linarith⟩
    · exact Or.inr (hC.shift_exc_subset hu hJ)
  have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [hO, add_zero, measure_preimage_add] at hm
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)) hm

/-- Strict Q-growth. -/
theorem Canon.Q_growth_strict {x y z : ℝ} (hτx : τ ≤ x) (hy : 0 ≤ y) (hxyz : x + y ≤ z)
    (hz : z < 1 + h) : strip (Jset M) h x + strip M h y ≤ strip (Jset M) h z := by
  have hMm := hC.toMon.measurableSet
  have hJm := measurableSet_Jset hC.toMon
  have haddM := hC.addM hhM hh
  have haddJ := hC.addJ hhM hh
  have hJ0 := hC.J0 hhM hh
  by_cases hzero : volume (Jset M ∩ Icc 0 x) = 0
  · have hQ0 : strip (Jset M) h x = 0 := by
      unfold strip
      have : Jset M ∩ Ioc (x - h) x ⊆ Jset M ∩ Icc 0 x := by
        rintro t ⟨ht, -, h2⟩; exact ⟨ht, hJ0 t ht, h2⟩
      have := measure_mono (μ := volume) this
      rw [hzero, nonpos_iff_eq_zero] at this
      rw [this]; rfl
    rw [hQ0, zero_add]
    exact (hC.P_le_Q_shift hhM hh y).trans (hC.Q_mono hhM hh (by linarith))
  rw [strip_eq_per hh hJm hJ0 haddJ, strip_eq_per hh hMm hC.nonneg haddM,
    strip_eq_per hh hJm hJ0 haddJ]
  have hfinx : volume (Jset M ∩ Icc 0 x) ≠ ⊤ := vol_inter_Icc_ne_top _ _
  set vx := (volume (Jset M ∩ Icc 0 x)).toReal
  have hvx : 0 < vx := ENNReal.toReal_pos hzero hfinx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε' := min ε (vx / 2)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  obtain ⟨K, hKsub, hK, hKd⟩ := (hJm.inter measurableSet_Icc).exists_isCompact_sdiff_lt hfinx
    (ε := ENNReal.ofReal ε') (by simpa using hε')
  have hKd' : (volume ((Jset M ∩ Icc 0 x) \ K)).toReal < ε' := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hKd
    rwa [ENNReal.toReal_ofReal hε'.le] at this
  have hK0 : K.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    rw [Set.diff_empty] at hKd'
    linarith [min_le_right ε (vx / 2)]
  set B := M ∩ Icc 0 y
  have hB : IsCompact B := compact_prefix hC.closed y
  have hB0 : B.Nonempty := ⟨0, hC.zero, le_rfl, hy⟩
  have hKB : K + B ⊆ Jset M ∩ Icc 0 z := by
    rintro _ ⟨s, hs, t, ⟨ht, ht0, ht1⟩, rfl⟩
    obtain ⟨hsJ, hs0, hs1⟩ := hKsub hs
    exact ⟨Jset_add hC.toMon hsJ ht, by linarith, by linarith⟩
  have hrm := per_add_ge hh hK hB hK0 hB0
  have hmono := per_mono (h := h) hKB
  have hlt : per h K + per h B < h := by
    by_contra hge
    push Not at hge
    have hfull : h ≤ per h (K + B) := by
      have := min_eq_left hge; rw [this] at hrm; exact hrm
    have h1 := perSet_eq_univ_of_full hh (hK.add hB) hfull 1
    exact one_not_mem_Jset hC.toMon (mem_of_perSet hh haddJ hKB h1 (by linarith))
  rw [min_eq_right hlt.le] at hrm
  have happ := per_sub_le hh (hJm.inter measurableSet_Icc) hK.measurableSet hfinx (h := h)
  linarith [min_le_left ε (vx / 2)]

/-- **Q-growth.** -/
theorem Canon.Q_growth {x y z : ℝ} (hτx : τ ≤ x) (hy : 0 ≤ y) (hxyz : x + y ≤ z)
    (hz : z ≤ 1 + h) : strip (Jset M) h x + strip M h y ≤ strip (Jset M) h z := by
  rcases hz.lt_or_eq with hz | hz
  · exact hC.Q_growth_strict hhM hh hτx hy hxyz hz
  rcases hy.lt_or_eq with hy0 | hy0
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    set δ' := min δ y
    have hδ' : 0 < δ' := lt_min hδ hy0
    have h1 := hC.Q_growth_strict hhM hh (x := x) (y := y - δ') (z := z - δ') hτx
      (by linarith [min_le_right δ y]) (by linarith) (by linarith)
    have h2 := hC.P_lip hhM hh (s := y - δ') (s' := y) (by linarith)
    have h3 := hC.Q_mono hhM hh (s := z - δ') (s' := z) (by linarith)
    linarith [min_le_left δ y]
  · rw [← hy0, hC.P_zero hhM hh, add_zero]
    exact hC.Q_mono hhM hh (by linarith)

/-! ### Words and clock shortening -/

/-- **Ordinary words with overrun.**
`Σ P(sᵢ) ≤ P(min(Σsᵢ, B)) + (Σsᵢ - B)₊` for `0 ≤ B ≤ c + h`. -/
theorem Canon.P_over {B : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ 1 - τ + h) :
    ∀ L : List ℝ, (∀ s ∈ L, 0 ≤ s) →
      (L.map (strip M h)).sum ≤ strip M h (min L.sum B) + max 0 (L.sum - B) := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.sum_nil]
    rw [min_eq_left hB0, hC.P_zero hhM hh]; simp
  | cons x L ih =>
    intro hL
    have hx : 0 ≤ x := hL x (by simp)
    have hL' : ∀ s ∈ L, 0 ≤ s := fun s hs => hL s (by simp [hs])
    have ih := ih hL'
    have hS : 0 ≤ L.sum := List.sum_nonneg hL'
    simp only [List.map_cons, List.sum_cons]
    rcases le_total B L.sum with h1 | h1
    · -- the tail already overruns
      rw [min_eq_right h1, max_eq_right (by linarith)] at ih
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have := strip_le_self hh hC.toMon.measurableSet hC.nonneg (hC.addM hhM hh) hx
      linarith
    · rw [min_eq_left h1, max_eq_left (by linarith)] at ih
      rcases le_total (x + L.sum) B with h2 | h2
      · rw [min_eq_left h2, max_eq_left (by linarith)]
        have := hC.P_growth hhM hh hx hS le_rfl (by linarith)
        linarith
      · rw [min_eq_right h2, max_eq_right (by linarith)]
        have g1 := hC.P_growth hhM hh (x := B - L.sum) (y := L.sum) (z := B) (by linarith) hS
          (by linarith) hB
        have g2 := hC.P_lip hhM hh (s := B - L.sum) (s' := x) (by linarith)
        linarith

/-- **P-word budget with overrun.** `Σ P(sᵢ) ≤ h + (Σ sᵢ - (c + h))₊`. -/
theorem Canon.P_word_budget (L : List ℝ) (hL : ∀ s ∈ L, 0 ≤ s) :
    (L.map (strip M h)).sum ≤ h + max 0 (L.sum - (1 - τ + h)) := by
  have := hC.P_over hhM hh (B := 1 - τ + h) (by linarith [hC.τlt]) le_rfl L hL
  linarith [hC.P_le_h hhM hh (min L.sum (1 - τ + h))]

/-- **Q-word budget with overrun** (ordinary clocks shortened, safe clock fixed). -/
theorem Canon.Q_word_budget {z : ℝ} (hτz : τ ≤ z) (hz : z ≤ 1 + h) (L : List ℝ)
    (hL : ∀ s ∈ L, 0 ≤ s) :
    strip (Jset M) h z + (L.map (strip M h)).sum ≤ h + max 0 (z + L.sum - (1 + h)) := by
  have hover := hC.P_over hhM hh (B := 1 + h - z) (by linarith) (by linarith) L hL
  have hS : 0 ≤ L.sum := List.sum_nonneg hL
  have hm0 : 0 ≤ min L.sum (1 + h - z) := le_min hS (by linarith)
  have hg := hC.Q_growth hhM hh (x := z) (y := min L.sum (1 + h - z))
    (z := z + min L.sum (1 + h - z)) hτz hm0 le_rfl (by linarith [min_le_right L.sum (1 + h - z)])
  have hQ := hC.Q_le_h hhM hh (z + min L.sum (1 + h - z))
  have : max 0 (L.sum - (1 + h - z)) = max 0 (z + L.sum - (1 + h)) := by ring_nf
  linarith

end Growth

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.Line`
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace Leanify.ScalarR4

theorem vol_preimage_sub_const (S : Set ℝ) (b : ℝ) : volume {z : ℝ | z - b ∈ S} = volume S := by
  have : {z : ℝ | z - b ∈ S} = (fun z => z + (-b)) ⁻¹' S := by ext z; simp [sub_eq_add_neg]
  rw [this, measure_preimage_add_right]

theorem vol_reflect_gen (S : Set ℝ) (c : ℝ) : volume {t : ℝ | c - t ∈ S} = volume S :=
  vol_reflect_c S c

/-- **Real-line Brunn–Minkowski.** -/
theorem bm {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B) (hA0 : A.Nonempty)
    (hB0 : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  set a1 := sSup A
  set b0 := sInf B
  have ha1 : a1 ∈ A := hA.sSup_mem hA0
  have hb0 : b0 ∈ B := hB.sInf_mem hB0
  set S1 := {z : ℝ | z - b0 ∈ A}
  set S2 := {z : ℝ | z - a1 ∈ B}
  have hS2m : MeasurableSet S2 := hB.isClosed.measurableSet.preimage (measurable_id.sub_const _)
  have hsub : S1 ∪ S2 ⊆ A + B := by
    rintro z (hz | hz)
    · exact ⟨z - b0, hz, b0, hb0, by ring⟩
    · exact ⟨a1, ha1, z - a1, hz, by ring⟩
  have hint : S1 ∩ S2 ⊆ {a1 + b0} := by
    rintro z ⟨h1, h2⟩
    have e1 : z - b0 ≤ a1 := le_csSup hA.bddAbove h1
    have e2 : b0 ≤ z - a1 := csInf_le hB.bddBelow h2
    simp only [mem_singleton_iff]; linarith
  have hnull : volume (S1 ∩ S2) = 0 := by
    have := measure_mono (μ := volume) hint
    rwa [Real.volume_singleton, nonpos_iff_eq_zero] at this
  have key := measure_union_add_inter S1 hS2m (μ := volume)
  rw [hnull, add_zero, vol_preimage_sub_const, vol_preimage_sub_const] at key
  rw [← key]; exact measure_mono hsub

/-- `iterSum n K = {0} + K + ⋯ + K` (`n` copies of `K`). -/
def iterSum : ℕ → Set ℝ → Set ℝ
  | 0, _ => {0}
  | n + 1, K => iterSum n K + K

theorem iterSum_compact {K : Set ℝ} (hK : IsCompact K) : ∀ n, IsCompact (iterSum n K)
  | 0 => isCompact_singleton
  | n + 1 => (iterSum_compact hK n).add hK

theorem iterSum_nonempty {K : Set ℝ} (hK : K.Nonempty) : ∀ n, (iterSum n K).Nonempty
  | 0 => singleton_nonempty _
  | n + 1 => (iterSum_nonempty hK n).add hK

theorem iterSum_vol {K : Set ℝ} (hK : IsCompact K) (hK0 : K.Nonempty) :
    ∀ n : ℕ, (n : ℝ≥0∞) * volume K ≤ volume (iterSum n K)
  | 0 => by simp
  | n + 1 => by
    have ih := iterSum_vol hK hK0 n
    have := bm (iterSum_compact hK n) hK (iterSum_nonempty hK0 n) hK0
    calc ((n + 1 : ℕ) : ℝ≥0∞) * volume K = n * volume K + volume K := by push_cast; ring
      _ ≤ volume (iterSum n K) + volume K := add_le_add ih le_rfl
      _ ≤ volume (iterSum (n + 1) K) := this

/-- An `(n+1)`-fold sum stays in an additive set and in the dilated interval. -/
theorem iterSum_subset {X : Set ℝ} (hadd : ∀ s ∈ X, ∀ t ∈ X, s + t ∈ X) {K : Set ℝ} {lo hi : ℝ}
    (hK : K ⊆ X ∩ Icc lo hi) :
    ∀ n : ℕ, iterSum (n + 1) K ⊆ X ∩ Icc ((n + 1) * lo) ((n + 1) * hi)
  | 0 => by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    rw [iterSum, mem_singleton_iff] at hu; subst hu
    have := hK hv
    show 0 + v ∈ _
    simpa using this
  | n + 1 => by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    have h1 := iterSum_subset hadd hK n hu
    have h2 := hK hv
    refine ⟨hadd _ h1.1 _ h2.1, ?_, ?_⟩
    · push_cast; nlinarith [h1.2.1, h2.2.1]
    · push_cast; nlinarith [h1.2.2, h2.2.2]

/-- **Reflected receiver.**  For every compact `K` of the source, the translated `ℓ`-fold image
and the reflection of the receiver meet in a null set; then
`ℓ |S| + |R| ≤ max (ℓ sr + σ) (h - rl) - min (ℓ sl + σ) (h - rr)`. -/
theorem receiver_bound {S R : Set ℝ} (hS : MeasurableSet S) (hR : MeasurableSet R)
    {sl sr rl rr σ h : ℝ} (hSi : S ⊆ Icc sl sr) (hRi : R ⊆ Icc rl rr) (hrr : rl ≤ rr)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hnull : ∀ K, IsCompact K → K ⊆ S → K.Nonempty →
      volume ({x | x - σ ∈ iterSum ℓ K} ∩ {x | h - x ∈ R}) = 0) :
    ℓ * (volume S).toReal + (volume R).toReal ≤
      max (ℓ * sr + σ) (h - rl) - min (ℓ * sl + σ) (h - rr) := by
  have hSf : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hSi)
  have hRf : volume R ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hRi)
  set H := max (ℓ * sr + σ) (h - rl) - min (ℓ * sl + σ) (h - rr)
  set R' := {x : ℝ | h - x ∈ R}
  have hR'm : MeasurableSet R' := hR.preimage (measurable_const.sub measurable_id)
  have hR'v : volume R' = volume R := vol_reflect_gen R h
  have hR'i : R' ⊆ Icc (min (ℓ * sl + σ) (h - rr)) (max (ℓ * sr + σ) (h - rl)) := by
    intro x hx
    have := hRi hx
    exact ⟨le_trans (min_le_right _ _) (by linarith [this.2]),
      le_trans (by linarith [this.1]) (le_max_right _ _)⟩
  have hHnn : (volume R).toReal ≤ H := by
    have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono (μ := volume) hR'i)
    rw [Real.volume_Icc, hR'v] at this
    have hH0 : 0 ≤ H := by
      have := le_max_right (ℓ * sr + σ) (h - rl)
      have := min_le_right (ℓ * sl + σ) (h - rr)
      linarith
    rwa [ENNReal.toReal_ofReal hH0] at this
  -- compact approximations
  have hK : ∀ K, IsCompact K → K ⊆ S → ℓ * (volume K).toReal + (volume R).toReal ≤ H := by
    intro K hKc hKS
    rcases K.eq_empty_or_nonempty with he | hne
    · rw [he]; simpa using hHnn
    set I := {x : ℝ | x - σ ∈ iterSum ℓ K}
    have hIm : MeasurableSet I :=
      (iterSum_compact hKc ℓ).isClosed.measurableSet.preimage (measurable_id.sub_const _)
    have hIv : volume I = volume (iterSum ℓ K) := vol_preimage_sub_const _ _
    have hIi : I ⊆ Icc (min (ℓ * sl + σ) (h - rr)) (max (ℓ * sr + σ) (h - rl)) := by
      intro x hx
      obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
      have := iterSum_subset (X := univ) (fun _ _ _ _ => trivial)
        (show K ⊆ univ ∩ Icc sl sr from fun z hz => ⟨trivial, hSi (hKS hz)⟩) n hx
      push_cast at this ⊢
      exact ⟨le_trans (min_le_left _ _) (by linarith [this.2.1]),
        le_trans (by linarith [this.2.2]) (le_max_left _ _)⟩
    have hun := measure_union_add_inter I hR'm (μ := volume)
    rw [hnull K hKc hKS hne, add_zero] at hun
    have hle : volume (I ∪ R') ≤ ENNReal.ofReal H := by
      have := measure_mono (μ := volume) (union_subset hIi hR'i)
      rwa [Real.volume_Icc] at this
    rw [hun, hIv, hR'v] at hle
    have hbm := iterSum_vol hKc hne ℓ
    have h1 : (ℓ : ℝ≥0∞) * volume K + volume R ≤ ENNReal.ofReal H :=
      le_trans (add_le_add hbm le_rfl) hle
    have hKf : volume K ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hKS)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hKf) hRf,
      ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
    have hH0 : 0 ≤ H := le_trans ENNReal.toReal_nonneg hHnn
    rwa [ENNReal.toReal_ofReal hH0] at h2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨K, hKS, hKc, hKv⟩ := hS.exists_isCompact_lt_add hSf
    (ε := ENNReal.ofReal (ε / ℓ)) (by simpa using div_pos hε hℓ0)
  have hKf : volume K ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hKS)
  have := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨hKf, ENNReal.ofReal_ne_top⟩) hKv
  rw [ENNReal.toReal_add hKf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at this
  have hb := hK K hKc hKS
  have : (ℓ : ℝ) * (volume S).toReal ≤ ℓ * (volume K).toReal + ε := by
    have := mul_le_mul_of_nonneg_left this.le hℓ0.le
    rw [mul_add, mul_div_cancel₀ _ hℓ0.ne'] at this; exact this
  linarith

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.WordSem`
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped Pointwise ENNReal

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-- Canonical source with least positive generator `a`. -/
structure WCtx (M : Set ℝ) (τ a : ℝ) : Prop where
  C : Canon M τ
  amem : a ∈ M
  apos : 0 < a
  amin : ∀ m ∈ M, 0 < m → a ≤ m

theorem exists_wctx {M : Set ℝ} {τ : ℝ} (hC : Canon M τ) : ∃ a, WCtx M τ a ∧ a ≤ τ := by
  obtain ⟨a, ha, ha0, haτ, hmin⟩ := hC.exists_min
  exact ⟨a, ⟨hC, ha, ha0, hmin⟩, haτ⟩

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

theorem WCtx.Mm : MeasurableSet M := W.C.toMon.measurableSet
theorem WCtx.Jm : MeasurableSet (Jset M) := measurableSet_Jset W.C.toMon
theorem WCtx.J0 : ∀ x ∈ Jset M, 0 ≤ x := fun x hx => W.C.nonneg x hx.1

omit W in
/-- `intervalMass X s = intervalMass X (s - h) + |X ∩ (s-h, s]|`. -/
theorem split_mass {X : Set ℝ} (hX : MeasurableSet X) (hX0 : ∀ x ∈ X, 0 ≤ x) {h : ℝ}
    (hh : 0 ≤ h) (s : ℝ) : intervalMass X s = intervalMass X (s - h) + strip X h s := by
  unfold intervalMass strip
  have hU : X ∩ Icc 0 s = (X ∩ Icc 0 (s - h)) ∪ (X ∩ Ioc (s - h) s) := by
    ext x; constructor
    · rintro ⟨hx, h1, h2⟩
      by_cases hxs : x ≤ s - h
      · exact Or.inl ⟨hx, h1, hxs⟩
      · exact Or.inr ⟨hx, lt_of_not_ge hxs, h2⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, h1, by linarith⟩
      · exact ⟨hx, hX0 x hx, h2⟩
  have hD : Disjoint (X ∩ Icc 0 (s - h)) (X ∩ Ioc (s - h) s) := by
    rw [Set.disjoint_left]; rintro x ⟨-, -, h1⟩ ⟨-, h2, -⟩; linarith
  rw [hU, measure_union hD (hX.inter measurableSet_Ioc),
    ENNReal.toReal_add (vol_inter_Icc_ne_top _ _)]
  exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)

theorem WCtx.F_split (s : ℝ) : intervalMass M s = intervalMass M (s - a) + strip M a s :=
  split_mass W.Mm W.C.nonneg W.apos.le s
theorem WCtx.T_split (s : ℝ) :
    intervalMass (Jset M) s = intervalMass (Jset M) (s - a) + strip (Jset M) a s :=
  split_mass W.Jm W.J0 W.apos.le s

theorem WCtx.F_small {x : ℝ} (hx : x ≤ a) : intervalMass M x = 0 := by
  unfold intervalMass
  have : M ∩ Icc 0 x ⊆ {0, a} := by
    rintro t ⟨ht, h1, h2⟩
    rcases h1.lt_or_eq with h1 | h1
    · have := W.amin t ht h1
      exact Or.inr (le_antisymm (by linarith) this)
    · exact Or.inl h1.symm
  have h := measure_mono (μ := volume) this
  have h0 : volume ({0, a} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  rw [h0, nonpos_iff_eq_zero] at h
  rw [h]; rfl

theorem WCtx.T_small {x : ℝ} (hx : x ≤ τ) : intervalMass (Jset M) x = 0 := by
  unfold intervalMass
  have h := measure_mono (μ := volume)
    (inter_subset_inter_right (Jset M) (Icc_subset_Icc (le_refl (0:ℝ)) hx))
  rw [W.C.birth, nonpos_iff_eq_zero] at h
  rw [h]; rfl

omit W in
/-- Telescoping over strips. -/
theorem tele {X : Set ℝ} (hsplit : ∀ s, intervalMass X s = intervalMass X (s - a) + strip X a s)
    (d : ℝ) (lo : ℕ) : ∀ k : ℕ,
      ∑ j ∈ Finset.Ico lo (lo + k), strip X a (d - j * a) =
        intervalMass X (d - lo * a) - intervalMass X (d - (lo + k : ℕ) * a)
  | 0 => by simp
  | k + 1 => by
    rw [show lo + (k + 1) = (lo + k) + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      tele hsplit d lo k]
    have := hsplit (d - (lo + k : ℕ) * a)
    rw [show d - ((lo + k : ℕ) : ℝ) * a - a = d - ((lo + k + 1 : ℕ) : ℝ) * a by push_cast; ring]
      at this
    linarith

omit W in
theorem tele' {X : Set ℝ} (hsplit : ∀ s, intervalMass X s = intervalMass X (s - a) + strip X a s)
    (d : ℝ) {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ j ∈ Finset.Ico lo hi, strip X a (d - j * a) =
      intervalMass X (d - lo * a) - intervalMass X (d - hi * a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact tele hsplit d lo k

/-- `P_a(s) ≤ s - a` for `s ≥ a`. -/
theorem WCtx.P_last {s : ℝ} (hs : a ≤ s) : strip M a s ≤ s - a := by
  unfold strip
  have : M ∩ Ioc (s - a) s ⊆ Icc a s := by
    rintro t ⟨ht, h1, h2⟩; exact ⟨W.amin t ht (by linarith), h2⟩
  have := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono (μ := volume) this)
  rwa [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at this

/-- `Q_a(s) ≤ s - τ` for `s ≥ τ`. -/
theorem WCtx.Q_last {s : ℝ} (hs : τ ≤ s) : strip (Jset M) a s ≤ s - τ := by
  unfold strip
  have hsub : Jset M ∩ Ioc (s - a) s ⊆ (Jset M ∩ Icc 0 τ) ∪ Ioc τ s := by
    rintro t ⟨ht, h1, h2⟩
    by_cases htτ : t ≤ τ
    · exact Or.inl ⟨ht, W.J0 t ht, htτ⟩
    · exact Or.inr ⟨lt_of_not_ge htτ, h2⟩
  have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [W.C.birth, zero_add, Real.volume_Ioc] at hm
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rwa [ENNReal.toReal_ofReal (by linarith)] at this

/-- `F(x) ≤ T(τ + x)` (`τ + M ⊆ J` a.e.). -/
theorem WCtx.F_le_T_shift {x : ℝ} (hx : 0 ≤ x) :
    intervalMass M x ≤ intervalMass (Jset M) (τ + x) := by
  unfold intervalMass
  have hsub : M ∩ Icc 0 x ⊆ ((fun u => τ + u) ⁻¹' (Jset M ∩ Icc 0 (τ + x))) ∪
      {y | y ∈ M ∧ 1 - τ - y ∈ M} := by
    rintro u ⟨hu, h1, h2⟩
    by_cases hJ : τ + u ∈ Jset M
    · exact Or.inl ⟨hJ, by linarith [W.C.τpos], by linarith⟩
    · exact Or.inr (W.C.shift_exc_subset hu hJ)
  have hm := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [W.C.overlap_null, add_zero, measure_preimage_add] at hm
  exact ENNReal.toReal_mono (vol_inter_Icc_ne_top _ _) hm

omit W in
/-- Compact inner approximation: if every compact `K ⊆ S` has `c·|K| + r ≤ B`, so has `S`. -/
theorem inner_bound {S : Set ℝ} (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) {c r B : ℝ}
    (hc : 0 ≤ c) (hK : ∀ K, IsCompact K → K ⊆ S → c * (volume K).toReal + r ≤ B) :
    c * (volume S).toReal + r ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases hc.lt_or_eq with hc0 | hc0
  · obtain ⟨K, hKS, hKc, hKv⟩ := hS.exists_isCompact_lt_add hSf
      (ε := ENNReal.ofReal (ε / c)) (by simpa using div_pos hε hc0)
    have hKf : volume K ≠ ⊤ := ne_top_of_le_ne_top hSf (measure_mono hKS)
    have := ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨hKf, ENNReal.ofReal_ne_top⟩) hKv
    rw [ENNReal.toReal_add hKf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
      at this
    have hb := hK K hKc hKS
    have := mul_le_mul_of_nonneg_left this.le hc
    rw [mul_add, mul_div_cancel₀ _ hc0.ne'] at this
    linarith
  · have := hK ∅ isCompact_empty (empty_subset _)
    rw [← hc0] at this ⊢
    simp only [zero_mul, zero_add] at this ⊢
    linarith

/-- Dilation `ℓ·F(x) ≤ F(ℓx)`, and the same for `T`. -/
theorem WCtx.dil (kindJ : Bool) {x : ℝ} (hx : 0 ≤ x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ℓ * intervalMass (if kindJ then Jset M else M) x ≤
      intervalMass (if kindJ then Jset M else M) (ℓ * x) := by
  set X := if kindJ then Jset M else M with hXdef
  have hXm : MeasurableSet X := by rw [hXdef]; split_ifs; exacts [W.Jm, W.Mm]
  have hadd : ∀ s ∈ X, ∀ t ∈ X, s + t ∈ X := by
    rw [hXdef]; split_ifs
    · exact fun s hs t ht => Jset_add W.C.toMon hs ht.1
    · exact fun s hs t ht => W.C.add s hs t ht
  have h := inner_bound (S := X ∩ Icc 0 x) (hXm.inter measurableSet_Icc) (vol_inter_Icc_ne_top _ _)
    (c := ℓ) (r := 0) (B := intervalMass X (ℓ * x)) (by positivity) (by
      intro K hKc hKS
      rw [add_zero]
      rcases K.eq_empty_or_nonempty with he | hne
      · rw [he]; simp [intervalMass_nonneg]
      obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
      have hsub := iterSum_subset hadd hKS n
      have hv := iterSum_vol hKc hne (n + 1)
      have hKf : volume K ≠ ⊤ := ne_top_of_le_ne_top (vol_inter_Icc_ne_top X x)
        (measure_mono hKS)
      have h2 : volume (iterSum (n + 1) K) ≤ volume (X ∩ Icc 0 (((n + 1 : ℕ) : ℝ) * x)) :=
        measure_mono (fun z hz => by
          have := hsub hz; push_cast at this ⊢
          exact ⟨this.1, by nlinarith [this.2.1], this.2.2⟩)
      have := ENNReal.toReal_mono (vol_inter_Icc_ne_top _ _) (hv.trans h2)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
      exact this)
  rw [add_zero] at h
  exact h

end

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.WordCheck`
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-! ### Semantics -/

section Sem
variable {M : Set ℝ} {τ a : ℝ}

/-- The certificate variables. -/
def Xw (M : Set ℝ) (a d : ℝ) (n x : ℕ) : ℝ :=
  if x < n then strip M a (d - x * a) else strip (Jset M) a (d - (x - n : ℕ) * a)

def dotw (v : ℕ → ℚ) (N : ℕ) (X : ℕ → ℝ) : ℝ := ∑ x ∈ Finset.range N, (v x : ℝ) * X x

theorem dotw_add (v w : ℕ → ℚ) (N : ℕ) (X : ℕ → ℝ) :
    dotw (fun x => v x + w x) N X = dotw v N X + dotw w N X := by
  simp [dotw, add_mul, Finset.sum_add_distrib]
theorem dotw_sub (v w : ℕ → ℚ) (N : ℕ) (X : ℕ → ℝ) :
    dotw (fun x => v x - w x) N X = dotw v N X - dotw w N X := by
  simp [dotw, sub_mul, Finset.sum_sub_distrib]
theorem dotw_neg (v : ℕ → ℚ) (N : ℕ) (X : ℕ → ℝ) :
    dotw (fun x => -v x) N X = -dotw v N X := by
  simp [dotw, Finset.sum_neg_distrib]
theorem dotw_smul (k : ℚ) (v : ℕ → ℚ) (N : ℕ) (X : ℕ → ℝ) :
    dotw (fun x => k * v x) N X = k * dotw v N X := by
  simp [dotw, Finset.mul_sum, mul_assoc]
theorem dotw_zero (N : ℕ) (X : ℕ → ℝ) : dotw (fun _ => 0) N X = 0 := by simp [dotw]
theorem dotw_ind {j N : ℕ} (hj : j < N) (X : ℕ → ℝ) : dotw (WCert.vind j) N X = X j := by
  unfold dotw WCert.vind
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h
theorem dotw_rng {lo hi N : ℕ} (hhi : hi ≤ N) (X : ℕ → ℝ) :
    dotw (WCert.vrng lo hi) N X = ∑ x ∈ Finset.Ico lo hi, X x := by
  unfold dotw WCert.vrng
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun x => lo ≤ x ∧ x < hi)]
  rw [Finset.sum_eq_zero (s := Finset.filter (fun x => ¬(lo ≤ x ∧ x < hi)) _)
    (fun x hx => by simp only [Finset.mem_filter] at hx; simp [hx.2]), add_zero]
  have : Finset.filter (fun x => lo ≤ x ∧ x < hi) (Finset.range N) = Finset.Ico lo hi := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this]
  exact Finset.sum_congr rfl (fun x hx => by simp only [Finset.mem_Ico] at hx; simp [hx])

/-- The sum over the vector total. -/
theorem dotw_vecSum (c : WCert) (N : ℕ) (X : ℕ → ℝ) :
    ∀ L : List (ℚ × WRow), dotw (c.vecSum L) N X = (L.map (fun p => (p.1 : ℝ) * dotw (c.rowVec p.2) N X)).sum
  | [] => by simp [WCert.vecSum, dotw]
  | (w, r) :: rest => by
    have ih := dotw_vecSum c N X rest
    have : c.vecSum ((w, r) :: rest) = fun x => w * c.rowVec r x + c.vecSum rest x := by
      funext x
      simp only [WCert.vecSum]
      split
      · rename_i h; simp [h]
      · rfl
    rw [this, dotw_add, dotw_smul, ih]
    simp

theorem rhsSum_ev (c : WCert) (a t y : ℝ) :
    ∀ L : List (ℚ × WRow), (c.rhsSum L).ev a t y = (L.map (fun p => (p.1 : ℝ) * (c.rowRhs p.2).ev a t y)).sum
  | [] => by simp [WCert.rhsSum]
  | (w, r) :: rest => by
    simp [WCert.rhsSum, rhsSum_ev c a t y rest]

end Sem

end Leanify.ScalarR4

namespace Leanify.ScalarR4
theorem all_ok_append {l1 l2 : List WCert} (h1 : ∀ c ∈ l1, c.ok = true)
    (h2 : ∀ c ∈ l2, c.ok = true) : ∀ c ∈ l1 ++ l2, c.ok = true := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  exacts [h1 c h, h2 c h]
end Leanify.ScalarR4
end
end
