module
public import Erdos361Final.Models
public import CoreJia.Mass

@[expose] public section


/-! Lemma 8.32 (single-layer descent) and its telescope: verbatim copy of `Leanify.CapDescent.Assembly`
(sections Step and Telescope, port436 cea1bbc50, lines 19-514), namespace renamed to `Shortcut.W8.CapDescent`,
so that the heavy `Leanify.CapDescent.Assembly` (closure 2,428 modules) is not imported. -/


section
-- from `Leanify.CapDescent.Step`
set_option autoImplicit false
noncomputable section
namespace Shortcut.W8.CapDescent
open Erdos361.Final Erdos361.W0Contract MeasureTheory Set
open scoped BigOperators ENNReal

variable {Q : Type*} [AddCommGroup Q]

/-- The generated new layers, before closing. `R + 1` is the old top index. -/
inductive Gen (R : ℕ) (D : ℕ → Q → Set ℝ) (δ : ℝ) : ℕ → Q → ℝ → Prop
  | top (i : ℕ) (h : Q) (t : ℝ) : t ∈ D (R + 1) h → Gen R D δ i h t
  | plus (i g : ℕ) (h : Q) (t : ℝ) : i ≤ g → g ≤ R → t ∈ D g h →
      (g : ℝ) / (R : ℝ) + δ ≤ t → Gen R D δ i h t
  | minus (i g : ℕ) (h : Q) (t : ℝ) : i + 1 ≤ g → g ≤ R → t ∈ D g h →
      t ≤ (g : ℝ) / (R : ℝ) - δ → Gen R D δ i h t
  | base (h : Q) (t : ℝ) : t ∈ D 0 h → Gen R D δ 0 h t
  | mono (i j : ℕ) (h : Q) (t : ℝ) : i ≤ j → Gen R D δ j h t → Gen R D δ i h t
  | add (i j : ℕ) (h h' : Q) (s t : ℝ) : Gen R D δ i h s → Gen R D δ j h' t →
      Gen R D δ (min (i + j) R) (h + h') (s + t)

/-- The generated ordinary source, before closing. -/
inductive NGen (R : ℕ) (D : ℕ → Q → Set ℝ) (δ : ℝ) : Q → ℝ → Prop
  | zero : NGen R D δ 0 0
  | top (h : Q) (t : ℝ) : t ∈ D (R + 1) h → NGen R D δ h t
  | minus (g : ℕ) (h : Q) (t : ℝ) : 1 ≤ g → g ≤ R → t ∈ D g h →
      t ≤ (g : ℝ) / (R : ℝ) - δ → NGen R D δ h t
  | add (h h' : Q) (s t : ℝ) : NGen R D δ h s → NGen R D δ h' t →
      NGen R D δ (h + h') (s + t)

variable {R : ℕ} {η : Q} {D : ℕ → Q → Set ℝ} {δ : ℝ}

/-- Invariant of the new layers: a point generated in grade `i` either has old grade `≥ i + 1`
(capped), or has old grade `≥ i` and, if `i ≥ 1`, time at least `i/R + δ`. -/
theorem Gen.inv (hD : Layered (R + 1) η D) (hδ : 0 ≤ δ) {i : ℕ} {h : Q} {t : ℝ}
    (hg : Gen R D δ i h t) :
    t ∈ D (min (i + 1) (R + 1)) h ∨
      (t ∈ D (min i (R + 1)) h ∧ (1 ≤ i → (i : ℝ) / (R : ℝ) + δ ≤ t)) := by
  induction hg with
  | top i h t ht => exact Or.inl (hD.nested _ _ (min_le_right _ _) le_rfl h ht)
  | plus i g h t hig hgR ht htime =>
    refine Or.inr ⟨hD.nested _ _ (by omega) (by omega) h ht, fun _ => ?_⟩
    have : (i : ℝ) / R ≤ (g : ℝ) / R :=
      div_le_div_of_nonneg_right (by exact_mod_cast hig) (Nat.cast_nonneg _)
    linarith
  | minus i g h t hig hgR ht htime =>
    exact Or.inl (hD.nested _ _ (by omega) (by omega) h ht)
  | base h t ht => exact Or.inr ⟨by simpa using ht, fun h0 => absurd h0 (by omega)⟩
  | mono i j h t hij _ ih =>
    rcases ih with ih | ⟨ih, ht⟩
    · exact Or.inl (hD.nested _ _ (by omega) (by omega) h ih)
    · refine Or.inr ⟨hD.nested _ _ (by omega) (by omega) h ih, fun hi => ?_⟩
      have h1 := ht (by omega)
      have : (i : ℝ) / R ≤ (j : ℝ) / R :=
        div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)
      linarith
  | add i j h h' s t _ _ ih1 ih2 =>
    have hs : s ∈ D (min i (R + 1)) h := by
      rcases ih1 with a | a
      · exact hD.nested _ _ (by omega) (by omega) h a
      · exact a.1
    have ht : t ∈ D (min j (R + 1)) h' := by
      rcases ih2 with a | a
      · exact hD.nested _ _ (by omega) (by omega) h' a
      · exact a.1
    rcases ih1 with a | ⟨a, at'⟩
    · exact Or.inl (hD.nested _ _ (by omega) (min_le_right _ _) _
        (hD.additive _ _ (min_le_right _ _) (min_le_right _ _) h h' s t a ht))
    rcases ih2 with b | ⟨b, bt⟩
    · exact Or.inl (hD.nested _ _ (by omega) (min_le_right _ _) _
        (hD.additive _ _ (min_le_right _ _) (min_le_right _ _) h h' s t hs b))
    refine Or.inr ⟨hD.nested _ _ (by omega) (min_le_right _ _) _
      (hD.additive _ _ (min_le_right _ _) (min_le_right _ _) h h' s t a b), fun hk => ?_⟩
    have hs0 := hD.nonnegative _ (min_le_right _ _) h s a
    have ht0 := hD.nonnegative _ (min_le_right _ _) h' t b
    have hk' : ((min (i + j) R : ℕ) : ℝ) / R ≤ (i : ℝ) / R + (j : ℝ) / R := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left (i + j) R)
        (Nat.cast_nonneg _)
    have hi0 : (0 : ℝ) ≤ (i : ℝ) / R := by positivity
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / R := by positivity
    by_cases hi : 1 ≤ i
    · have h1 := at' hi
      by_cases hj : 1 ≤ j
      · have h2 := bt hj
        linarith
      · have hj' : (j : ℝ) / R = 0 := by
          have : j = 0 := by omega
          rw [this, Nat.cast_zero, zero_div]
        linarith
    · have hi' : (i : ℝ) / R = 0 := by
        have : i = 0 := by omega
        rw [this, Nat.cast_zero, zero_div]
      have h2 := bt (by omega)
      linarith

theorem Gen.mem_bottom (hD : Layered (R + 1) η D) (hδ : 0 ≤ δ) {i : ℕ} {h : Q} {t : ℝ}
    (hg : Gen R D δ i h t) : t ∈ D 0 h := by
  rcases hg.inv hD hδ with a | ⟨a, -⟩
  · exact hD.nested _ _ (Nat.zero_le _) (min_le_right _ _) h a
  · exact hD.nested _ _ (Nat.zero_le _) (min_le_right _ _) h a

/-- A generated top-grade point with time below `1 + δ` is an old top-layer point. -/
theorem Gen.mem_top (hD : Layered (R + 1) η D) (hR : 1 ≤ R) (hδ : 0 ≤ δ) {h : Q} {t : ℝ}
    (hg : Gen R D δ R h t) (ht : t < 1 + δ) : t ∈ D (R + 1) h := by
  rcases hg.inv hD hδ with a | ⟨-, a⟩
  · simpa using a
  · have h1 := a hR
    have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
    rw [div_self hR0] at h1
    linarith

/-- Invariant of the ordinary source: some old grade sum `a` with `t` in old layer `min a (R+1)`,
and time at most `a/R - δ` (or zero) while `a ≤ R`. -/
theorem NGen.inv (hD : Layered (R + 1) η D) (hδ : 0 ≤ δ) {h : Q} {t : ℝ}
    (hg : NGen R D δ h t) :
    ∃ a : ℕ, t ∈ D (min a (R + 1)) h ∧ (a ≤ R → t ≤ 0 ∨ t ≤ (a : ℝ) / (R : ℝ) - δ) := by
  induction hg with
  | zero => exact ⟨0, by simpa using hD.origin, fun _ => Or.inl le_rfl⟩
  | top h t ht => exact ⟨R + 1, by simpa using ht, fun h0 => absurd h0 (by omega)⟩
  | minus g h t hg1 hgR ht htime =>
    exact ⟨g, by rwa [min_eq_left (by omega)], fun _ => Or.inr htime⟩
  | add h h' s t _ _ ih1 ih2 =>
    obtain ⟨a, ha, hat⟩ := ih1
    obtain ⟨b, hb, hbt⟩ := ih2
    refine ⟨a + b, hD.nested _ _ (by omega) (min_le_right _ _) _
      (hD.additive _ _ (min_le_right _ _) (min_le_right _ _) h h' s t ha hb), fun hab => ?_⟩
    have ha0 : (0 : ℝ) ≤ (a : ℝ) / R := by positivity
    have hb0 : (0 : ℝ) ≤ (b : ℝ) / R := by positivity
    have hsum : ((a + b : ℕ) : ℝ) / R = (a : ℝ) / R + (b : ℝ) / R := by
      rw [Nat.cast_add, add_div]
    rw [hsum]
    rcases hat (by omega) with h1 | h1 <;> rcases hbt (by omega) with h2 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inr (by linarith)

theorem NGen.mem_bottom (hD : Layered (R + 1) η D) (hδ : 0 ≤ δ) {h : Q} {t : ℝ}
    (hg : NGen R D δ h t) : t ∈ D 0 h := by
  obtain ⟨a, ha, -⟩ := hg.inv hD hδ
  exact hD.nested _ _ (Nat.zero_le _) (min_le_right _ _) h ha

/-- A generated source point with time above `1 - δ` is an old top-layer point. -/
theorem NGen.mem_top (hD : Layered (R + 1) η D) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    {h : Q} {t : ℝ} (hg : NGen R D δ h t) (ht : 1 - δ < t) : t ∈ D (R + 1) h := by
  obtain ⟨a, ha, hat⟩ := hg.inv hD hδ
  by_cases haR : a ≤ R
  · exfalso
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have h1 : (a : ℝ) / R ≤ 1 := (div_le_one hR0).mpr (by exact_mod_cast haR)
    rcases hat haR with h2 | h2 <;> linarith
  · rwa [min_eq_right (by omega)] at ha

/-- The new layers. -/
def newLayers (R : ℕ) (D : ℕ → Q → Set ℝ) (δ : ℝ) : ℕ → Q → Set ℝ :=
  fun i h => closure {t | Gen R D δ i h t}

/-- The ordinary source. -/
def source (R : ℕ) (D : ℕ → Q → Set ℝ) (δ : ℝ) : Q → Set ℝ :=
  fun h => closure {t | NGen R D δ h t}

theorem newLayers_subset_bottom (hD : Layered (R + 1) η D) (hδ : 0 ≤ δ) (i : ℕ) (h : Q) :
    newLayers R D δ i h ⊆ D 0 h :=
  closure_minimal (fun _ ht => Gen.mem_bottom hD hδ ht) (hD.closed 0 (Nat.zero_le _) h)

theorem newLayers_zero (hD : Layered (R + 1) η D) (hδ : 0 ≤ δ) :
    newLayers R D δ 0 = D 0 := by
  funext h
  exact Subset.antisymm (newLayers_subset_bottom hD hδ 0 h)
    (fun t ht => subset_closure (Gen.base h t ht))

theorem source_subset_bottom (hD : Layered (R + 1) η D) (hδ : 0 ≤ δ) (h : Q) :
    source R D δ h ⊆ D 0 h :=
  closure_minimal (fun _ ht => NGen.mem_bottom hD hδ ht) (hD.closed 0 (Nat.zero_le _) h)

private theorem add_mem_closure {A B E : Set ℝ} (hAB : ∀ s ∈ A, ∀ t ∈ B, s + t ∈ E) {s t : ℝ}
    (hs : s ∈ closure A) (ht : t ∈ closure B) : s + t ∈ closure E :=
  map_mem_closure₂ continuous_add hs ht hAB

/-- A point of the closure of `S` near which `S` lies in a closed set `T` belongs to `T`. -/
private theorem mem_of_mem_closure_local {S T U : Set ℝ} (hU : IsOpen U) (hT : IsClosed T)
    (hST : ∀ t ∈ S, t ∈ U → t ∈ T) {x : ℝ} (hx : x ∈ closure S) (hxU : x ∈ U) : x ∈ T :=
  closure_minimal (show U ∩ S ⊆ T from fun t ht => hST t ht.2 ht.1) hT (hU.inter_closure ⟨hxU, hx⟩)

theorem newLayers_layered (hD : Layered (R + 1) η D) (hR : 1 ≤ R) (hδ : 0 < δ) :
    Layered R η (newLayers R D δ) where
  nonnegative i _ h t ht :=
    hD.nonnegative 0 (Nat.zero_le _) h t (newLayers_subset_bottom hD hδ.le i h ht)
  closed _ _ _ := isClosed_closure
  nested i j hij _ h := closure_mono fun t ht => Gen.mono i j h t hij ht
  origin := subset_closure (Gen.base 0 0 hD.origin)
  additive i j _ _ h h' s t hs ht :=
    add_mem_closure (fun s hs t ht => Gen.add i j h h' s t hs ht) hs ht
  avoids h1 := by
    refine hD.avoids (mem_of_mem_closure_local (isOpen_Iio (a := 1 + δ))
      (hD.closed (R + 1) le_rfl η) (fun t ht htU => Gen.mem_top hD hR hδ.le ht htU) h1 ?_)
    show (1 : ℝ) < 1 + δ
    linarith

theorem source_admissible (hD : Layered (R + 1) η D) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ < 1) :
    TargetAdmissible (source R D δ) η where
  nonnegative h t ht :=
    hD.nonnegative 0 (Nat.zero_le _) h t (source_subset_bottom hD hδ.le h ht)
  closed _ := isClosed_closure
  origin := subset_closure NGen.zero
  additive h h' s t hs ht :=
    add_mem_closure (fun s hs t ht => NGen.add h h' s t hs ht) hs ht
  avoids h1 := by
    refine hD.avoids (mem_of_mem_closure_local (isOpen_Ioi (a := 1 - δ))
      (hD.closed (R + 1) le_rfl η) (fun t ht htU => NGen.mem_top hD hR hδ.le hδ1 ht htU) h1 ?_)
    show 1 - δ < (1 : ℝ)
    linarith

/-! ### Counting -/

/-- Times within `δ` of some `g/R`, `1 ≤ g ≤ R`: the only points lost in the count. -/
def bad (R : ℕ) (δ : ℝ) : Set ℝ :=
  ⋃ g ∈ Finset.Icc 1 R, Ioo ((g : ℝ) / (R : ℝ) - δ) ((g : ℝ) / (R : ℝ) + δ)

private def ind (A : Set ℝ) (t : ℝ) : ℝ≥0∞ := A.indicator 1 t

private theorem ind_le {A B : Set ℝ} {t : ℝ} (h : t ∈ A → t ∈ B) : ind A t ≤ ind B t := by
  unfold ind
  by_cases hA : t ∈ A
  · rw [indicator_of_mem hA, indicator_of_mem (h hA)]
  · rw [indicator_of_notMem hA]
    exact zero_le

private theorem ind_le_one {A : Set ℝ} {t : ℝ} : ind A t ≤ 1 := by
  unfold ind
  by_cases hA : t ∈ A
  · rw [indicator_of_mem hA]; rfl
  · rw [indicator_of_notMem hA]
    exact zero_le

private theorem ind_of_mem {A : Set ℝ} {t : ℝ} (h : t ∈ A) : ind A t = 1 := by
  unfold ind
  rw [indicator_of_mem h]; rfl

private theorem ind_of_notMem {A : Set ℝ} {t : ℝ} (h : t ∉ A) : ind A t = 0 := by
  unfold ind
  rw [indicator_of_notMem h]

/-- Pointwise layer count: outside the bad set every point keeps its number of layers. -/
private theorem pointwise (R : ℕ) (D : ℕ → Q → Set ℝ) (δ : ℝ) (h : Q) (I : Set ℝ) (t : ℝ) :
    ∑ i ∈ Finset.range (R + 2), ind (D i h ∩ I) t ≤
      ind (source R D δ h ∩ I) t + ∑ i ∈ Finset.range (R + 1), ind (newLayers R D δ i h ∩ I) t +
        ((R : ℝ≥0∞) + 2) * ind (bad R δ) t := by
  by_cases hI : t ∈ I
  swap
  · rw [Finset.sum_eq_zero (fun i _ => ind_of_notMem (show t ∉ D i h ∩ I from fun hh => hI hh.2))]
    exact zero_le
  by_cases hb : t ∈ bad R δ
  · calc ∑ i ∈ Finset.range (R + 2), ind (D i h ∩ I) t
        ≤ ∑ _i ∈ Finset.range (R + 2), (1 : ℝ≥0∞) := Finset.sum_le_sum fun i _ => ind_le_one
      _ = ((R : ℝ≥0∞) + 2) * ind (bad R δ) t := by
        rw [ind_of_mem hb, Finset.sum_const, Finset.card_range]
        simp
      _ ≤ _ := le_add_self
  refine le_trans ?_ le_self_add
  by_cases htop : t ∈ D (R + 1) h
  · rw [Finset.sum_range_succ, add_comm]
    refine add_le_add (ind_le fun hh => ⟨subset_closure (NGen.top h t hh.1), hh.2⟩)
      (Finset.sum_le_sum fun i _ => ind_le fun hh => ⟨subset_closure (Gen.top i h t htop), hh.2⟩)
  by_cases hmin : ∃ g : ℕ, 1 ≤ g ∧ g ≤ R ∧ t ∈ D g h ∧ t ≤ (g : ℝ) / (R : ℝ) - δ
  · obtain ⟨g, hg1, hgR, hgt, hgm⟩ := hmin
    rw [Finset.sum_range_succ', add_comm]
    refine add_le_add (ind_le fun hh => ⟨subset_closure (NGen.minus g h t hg1 hgR hgt hgm), hh.2⟩)
      (Finset.sum_le_sum fun i hi => ind_le fun hh => ⟨subset_closure ?_, hh.2⟩)
    have hiR : i < R + 1 := Finset.mem_range.mp hi
    by_cases hig : i + 1 ≤ g
    · exact Gen.minus i g h t hig hgR hgt hgm
    · by_cases hi1 : i + 1 ≤ R
      · refine Gen.minus i (i + 1) h t le_rfl hi1 hh.1 (hgm.trans ?_)
        have : (g : ℝ) / R ≤ ((i + 1 : ℕ) : ℝ) / R :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : g ≤ i + 1))
            (Nat.cast_nonneg _)
        linarith
      · have : i + 1 = R + 1 := by omega
        exact absurd (this ▸ hh.1) htop
  · rw [Finset.sum_range_succ, ind_of_notMem (show t ∉ D (R + 1) h ∩ I from fun hh => htop hh.1), add_zero]
    refine le_trans (Finset.sum_le_sum (g := fun i => ind (newLayers R D δ i h ∩ I) t)
      fun i hi => ind_le fun hh => ⟨subset_closure ?_, hh.2⟩) le_add_self
    have hiR : i < R + 1 := Finset.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0
      exact Gen.base h t hh.1
    · refine Gen.plus i i h t le_rfl (by omega) hh.1 ?_
      by_contra hlt
      have h1 : (i : ℝ) / R - δ < t := by
        by_contra hle
        exact hmin ⟨i, by omega, by omega, hh.1, le_of_not_gt hle⟩
      exact hb (mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1, lt_of_not_ge hlt⟩)

private theorem measurable_ind {A : Set ℝ} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_one.indicator hA

private theorem lintegral_ind {A : Set ℝ} (hA : MeasurableSet A) :
    ∫⁻ t, ind A t = volume A :=
  lintegral_indicator_one hA

theorem measurableSet_bad (R : ℕ) (δ : ℝ) : MeasurableSet (bad R δ) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo

theorem volume_bad_le (R : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (bad R δ) ≤ ENNReal.ofReal ((R : ℝ) * (2 * δ)) := by
  calc volume (bad R δ)
      ≤ ∑ g ∈ Finset.Icc 1 R, volume (Ioo ((g : ℝ) / (R : ℝ) - δ) ((g : ℝ) / (R : ℝ) + δ)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _g ∈ Finset.Icc 1 R, ENNReal.ofReal (2 * δ) :=
        Finset.sum_congr rfl fun g _ => by rw [Real.volume_Ioo]; congr 1; ring
    _ = ENNReal.ofReal ((R : ℝ) * (2 * δ)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg R), ENNReal.ofReal_natCast]

/-- Fibrewise measure inequality. -/
theorem fiber_volume (hD : Layered (R + 1) η D) (δ : ℝ) (h : Q) (d : ℝ) :
    ∑ i ∈ Finset.range (R + 2), volume (D i h ∩ Icc 0 d) ≤
      volume (source R D δ h ∩ Icc 0 d) +
        ∑ i ∈ Finset.range (R + 1), volume (newLayers R D δ i h ∩ Icc 0 d) +
        ((R : ℝ≥0∞) + 2) * volume (bad R δ) := by
  have hmD : ∀ i ∈ Finset.range (R + 2), MeasurableSet (D i h ∩ Icc 0 d) := fun i hi =>
    (hD.closed i (by have := Finset.mem_range.mp hi; omega) h).measurableSet.inter
      measurableSet_Icc
  have hmY : ∀ i, MeasurableSet (newLayers R D δ i h ∩ Icc 0 d) := fun i =>
    isClosed_closure.measurableSet.inter measurableSet_Icc
  have hmN : MeasurableSet (source R D δ h ∩ Icc 0 d) :=
    isClosed_closure.measurableSet.inter measurableSet_Icc
  have e1 : ∫⁻ t, ∑ i ∈ Finset.range (R + 2), ind (D i h ∩ Icc 0 d) t =
      ∑ i ∈ Finset.range (R + 2), volume (D i h ∩ Icc 0 d) := by
    rw [lintegral_finsetSum _ (fun i hi => measurable_ind (hmD i hi))]
    exact Finset.sum_congr rfl fun i hi => lintegral_ind (hmD i hi)
  have e2 : ∫⁻ t, (ind (source R D δ h ∩ Icc 0 d) t +
      ∑ i ∈ Finset.range (R + 1), ind (newLayers R D δ i h ∩ Icc 0 d) t +
        ((R : ℝ≥0∞) + 2) * ind (bad R δ) t) =
      volume (source R D δ h ∩ Icc 0 d) +
        ∑ i ∈ Finset.range (R + 1), volume (newLayers R D δ i h ∩ Icc 0 d) +
        ((R : ℝ≥0∞) + 2) * volume (bad R δ) := by
    rw [lintegral_add_right _ ((measurable_ind (measurableSet_bad R δ)).const_mul _),
      lintegral_add_left (measurable_ind hmN),
      lintegral_finsetSum _ (fun i _ => measurable_ind (hmY i)),
      lintegral_const_mul _ (measurable_ind (measurableSet_bad R δ)), lintegral_ind hmN,
      lintegral_ind (measurableSet_bad R δ)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => lintegral_ind (hmY i)
  rw [← e1, ← e2]
  exact lintegral_mono fun t => pointwise R D δ h (Icc 0 d) t

/-- Fibrewise inequality for interval masses. -/
theorem fiber_mass (hD : Layered (R + 1) η D) {δ : ℝ} (hδ : 0 ≤ δ) (h : Q) (d : ℝ) :
    ∑ i ∈ Finset.range (R + 2), intervalMass (D i h) d ≤
      intervalMass (source R D δ h) d +
        ∑ i ∈ Finset.range (R + 1), intervalMass (newLayers R D δ i h) d +
        ((R : ℝ) + 2) * ((R : ℝ) * (2 * δ)) := by
  have key := fiber_volume hD δ h d
  have hbad : volume (bad R δ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_bad_le R hδ)
  have hsum : ∑ i ∈ Finset.range (R + 1), volume (newLayers R D δ i h ∩ Icc 0 d) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => CoreJia.intervalMass_finite _ _
  have hc : ((R : ℝ≥0∞) + 2) ≠ ∞ := by simp
  have hfin : volume (source R D δ h ∩ Icc 0 d) +
        ∑ i ∈ Finset.range (R + 1), volume (newLayers R D δ i h ∩ Icc 0 d) +
        ((R : ℝ≥0∞) + 2) * volume (bad R δ) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨CoreJia.intervalMass_finite _ _, hsum⟩,
      ENNReal.mul_ne_top hc hbad⟩
  have h2 := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_sum (fun i _ => CoreJia.intervalMass_finite _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨CoreJia.intervalMass_finite _ _, hsum⟩)
      (ENNReal.mul_ne_top hc hbad),
    ENNReal.toReal_add (CoreJia.intervalMass_finite _ _) hsum,
    ENNReal.toReal_sum (fun i _ => CoreJia.intervalMass_finite _ _), ENNReal.toReal_mul] at h2
  have h3 : (volume (bad R δ)).toReal ≤ (R : ℝ) * (2 * δ) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_bad_le R hδ)
  have h4 : ((R : ℝ≥0∞) + 2).toReal = (R : ℝ) + 2 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]
    simp
  rw [h4] at h2
  have h5 : ((R : ℝ) + 2) * (volume (bad R δ)).toReal ≤ ((R : ℝ) + 2) * ((R : ℝ) * (2 * δ)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  unfold intervalMass
  linarith

variable [Fintype Q]

/-- The mass inequality summed over the label group. -/
theorem mass_ineq (hD : Layered (R + 1) η D) {δ : ℝ} (hδ : 0 ≤ δ) (d : ℝ) :
    ∑ i ∈ Finset.range (R + 2), prefixMass (D i) d ≤
      prefixMass (source R D δ) d +
        ∑ i ∈ Finset.range (R + 1), prefixMass (newLayers R D δ i) d +
        ((R : ℝ) + 2) * ((R : ℝ) * (2 * δ)) := by
  have hc : (0 : ℝ) < (Fintype.card Q : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : Q)⟩
  have hE : ((R : ℝ) + 2) * ((R : ℝ) * (2 * δ)) =
      (∑ _g : Q, ((R : ℝ) + 2) * ((R : ℝ) * (2 * δ))) / (Fintype.card Q : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  unfold prefixMass
  rw [hE, ← Finset.sum_div, ← Finset.sum_div, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hc.le
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (R + 1)), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => fiber_mass hD hδ g d

/-- **Integer cap descent, one step.** A layered system with `m + 1 ≥ 3` layers is dominated, up
to `ε`, by the ordinary capacity plus a layered system with `m` layers and the same bottom layer.
Only the `Layered` axioms are used: no primality, coprimality, cyclicity or window restriction. -/
theorem step {η : Q} {m : ℕ} {D : ℕ → Q → Set ℝ} (hm : 2 ≤ m) (hD : Layered m η D)
    {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ D' : ℕ → Q → Set ℝ, Layered (m - 1) η D' ∧ D' 0 = D 0 ∧
      ((m : ℝ) + 1) * layerMass m D d ≤
        ordinarySup η d + (m : ℝ) * layerMass (m - 1) D' d + ε := by
  obtain ⟨R, rfl⟩ : ∃ R, m = R + 1 := ⟨m - 1, by omega⟩
  have hR : 1 ≤ R := by omega
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hpos : (0 : ℝ) < ((R : ℝ) + 2) * ((R : ℝ) * 2) := by positivity
  set δ : ℝ := min (1 / 2) (ε / (((R : ℝ) + 2) * ((R : ℝ) * 2))) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hpos)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδε : ((R : ℝ) + 2) * ((R : ℝ) * (2 * δ)) ≤ ε := by
    have h1 : δ * (((R : ℝ) + 2) * ((R : ℝ) * 2)) ≤ ε := (le_div_iff₀ hpos).mp (min_le_right _ _)
    calc ((R : ℝ) + 2) * ((R : ℝ) * (2 * δ)) = δ * (((R : ℝ) + 2) * ((R : ℝ) * 2)) := by ring
      _ ≤ ε := h1
  refine ⟨newLayers R D δ, by simpa using newLayers_layered hD hR hδ,
    newLayers_zero hD hδ.le, ?_⟩
  have hU : prefixMass (source R D δ) d ≤ ordinarySup η d :=
    le_csSup (ordinaryValues_bdd η hd) (Or.inr ⟨_, source_admissible hD hR hδ hδ1, rfl⟩)
  have hmass := mass_ineq hD hδ.le d
  have e1 : (((R + 1 : ℕ) : ℝ) + 1) * layerMass (R + 1) D d =
      ∑ i ∈ Finset.range (R + 2), prefixMass (D i) d := by
    unfold layerMass
    have hne : (((R + 1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [show ((R + 1 : ℕ) : ℝ) + 1 = ((R + 1 + 1 : ℕ) : ℝ) by push_cast; ring,
      ← mul_div_assoc, mul_div_cancel_left₀ _ hne]
  have e2 : ((R + 1 : ℕ) : ℝ) * layerMass (R + 1 - 1) (newLayers R D δ) d =
      ∑ i ∈ Finset.range (R + 1), prefixMass (newLayers R D δ i) d := by
    unfold layerMass
    have hne : (((R + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, ← mul_div_assoc, mul_div_cancel_left₀ _ hne]
  rw [e1, e2]
  linarith

end Shortcut.W8.CapDescent
end
end

section
-- from `Leanify.CapDescent.Telescope`
set_option autoImplicit false
noncomputable section
namespace Shortcut.W8.CapDescent
open Erdos361.Final Erdos361.W0Contract CoreJia
open scoped BigOperators

section Layers
variable {Q : Type*} [AddCommGroup Q] [Fintype Q]

/-- **Telescoped descent** in terms of the top index: from `m + 1` layers down to `k + 1 ≥ 2`
layers, with the same bottom layer; the unnormalised excess over the ordinary capacity does not
drop by more than `ε`. -/
theorem telescope {η : Q} {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {d : ℝ} (hd : 0 ≤ d) :
    ∀ {D : ℕ → Q → Set ℝ}, Layered m η D → ∀ {ε : ℝ}, 0 < ε →
      ∃ D' : ℕ → Q → Set ℝ, Layered k η D' ∧ D' 0 = D 0 ∧
        ((m : ℝ) + 1) * (layerMass m D d - ordinarySup η d) ≤
          ((k : ℝ) + 1) * (layerMass k D' d - ordinarySup η d) + ε := by
  induction m, hkm using Nat.le_induction with
  | base =>
    intro D hD ε hε
    exact ⟨D, hD, rfl, by linarith⟩
  | succ m hkm ih =>
    intro D hD ε hε
    obtain ⟨D₁, hD₁, h0, hstep⟩ := step (m := m + 1) (by omega) hD hd (half_pos hε)
    rw [Nat.add_sub_cancel] at hD₁ hstep
    obtain ⟨D₂, hD₂, h0', hrest⟩ := ih hD₁ (half_pos hε)
    refine ⟨D₂, hD₂, h0'.trans h0, ?_⟩
    push_cast at hstep ⊢
    nlinarith [hstep, hrest]

/-- **Telescoped descent** in terms of the number of layers: `p(Φ_p − U) ≤ r(Φ_r − U) + ε` for
`2 ≤ r ≤ p`. -/
theorem telescope_layers {η : Q} {r p : ℕ} (hr : 2 ≤ r) (hrp : r ≤ p) {d : ℝ} (hd : 0 ≤ d)
    {D : ℕ → Q → Set ℝ} (hD : Layered (p - 1) η D) {ε : ℝ} (hε : 0 < ε) :
    ∃ D' : ℕ → Q → Set ℝ, Layered (r - 1) η D' ∧ D' 0 = D 0 ∧
      (p : ℝ) * (layerMass (p - 1) D d - ordinarySup η d) ≤
        (r : ℝ) * (layerMass (r - 1) D' d - ordinarySup η d) + ε := by
  obtain ⟨D', hD', h0, h⟩ := telescope (k := r - 1) (m := p - 1) (by omega) (by omega) hd hD hε
  refine ⟨D', hD', h0, ?_⟩
  have e1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  have e2 : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
    rw [Nat.cast_sub (by omega)]; simp
  rwa [e1, e2] at h

end Layers

end Shortcut.W8.CapDescent
end
end

#print axioms Shortcut.W8.CapDescent.step
#print axioms Shortcut.W8.CapDescent.telescope_layers
