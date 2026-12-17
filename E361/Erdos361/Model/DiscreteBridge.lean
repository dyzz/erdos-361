module
public import Erdos361.Model.Final.Assembly
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section


/-!
# `DiscreteModelBridge` — complete proof

`Erdos361.Closure.discreteModelBridge : Erdos361.Final.DiscreteModelBridge`, no `sorry`.

Dependency DAG (blueprint numbering):
* Deletion side: `2A,2B → 3 → 4 → 5`, `6 → 7 → 8`, `5,8 → 9`
  (Lemma 4 calls Mathlib's `szemeredi_regularity` directly; `lemma1_regularity` is a restatement).
* Model side: `10` (closed additive model), `11` (avoidance), `12` (mass), `13` (optimizer),
  `14` (assembly `bridge_of_lemma9`, which consumes only `Lemma9Statement` and `10–13`).

Deviations from the blueprint are listed in `README.md`.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators Topology
namespace Erdos361.Closure
open Erdos361.Final Erdos361.W0Contract

/-! ## Deletion side: Lemmas 1–9 -/

section Graph

/-- Lemma 1 (M): equitable regularity with a size bound independent of the graph.
This is Mathlib's `szemeredi_regularity`, so it is proved. -/
theorem lemma1_regularity {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    ∃ T : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], l ≤ Fintype.card α →
      ∃ P : Finpartition (Finset.univ : Finset α), P.IsEquipartition ∧
        l ≤ P.parts.card ∧ P.parts.card ≤ T ∧ P.IsUniform G ε :=
  ⟨SzemerediRegularity.bound ε l, fun _ _ _ G _ hl => szemeredi_regularity G hε hl⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Lemma 2A (E): few vertices of `U` have low degree into a large `Y ⊆ V`. -/
theorem lemma2A_few_low_degree (G : SimpleGraph α) [DecidableRel G.Adj]
    {U V Y : Finset α} {β : ℝ} (hβ : 0 < β) (hU : U.Nonempty)
    (hreg : G.IsUniform β U V) (hY : Y ⊆ V) (hYsz : (V.card : ℝ) * β ≤ Y.card) :
    (((U.filter fun x =>
        ((Y.filter (G.Adj x)).card : ℝ) < ((G.edgeDensity U V : ℝ) - β) * Y.card).card : ℕ)
        : ℝ) < β * U.card := by
  classical
  set X := U.filter fun x =>
    ((Y.filter (G.Adj x)).card : ℝ) < ((G.edgeDensity U V : ℝ) - β) * Y.card with hX
  by_contra hcon
  push Not at hcon
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hXpos : (0 : ℝ) < X.card := lt_of_lt_of_le (by positivity) hcon
  have hXne : X.Nonempty := Finset.card_pos.1 (by exact_mod_cast hXpos)
  have hYne : Y.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Y with h | h
    · exfalso
      obtain ⟨x, hx⟩ := hXne
      have := (Finset.mem_filter.1 hx).2
      simp [h] at this
    · exact h
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hYne.card_pos
  have hcountN : (G.interedges X Y).card = ∑ x ∈ X, (Y.filter (G.Adj x)).card := by
    rw [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product]
    simp only [Finset.card_filter]
  have hcount : ((G.interedges X Y).card : ℝ) = ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ) := by
    rw [hcountN, Nat.cast_sum]
  have hlt : ((G.interedges X Y).card : ℝ) <
      X.card * (((G.edgeDensity U V : ℝ) - β) * Y.card) := by
    rw [hcount]
    calc ∑ x ∈ X, ((Y.filter (G.Adj x)).card : ℝ)
        < ∑ _x ∈ X, (((G.edgeDensity U V : ℝ) - β) * Y.card) :=
          Finset.sum_lt_sum_of_nonempty hXne fun x hx => (Finset.mem_filter.1 hx).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hdens : (G.edgeDensity X Y : ℝ) < (G.edgeDensity U V : ℝ) - β := by
    rw [SimpleGraph.edgeDensity_def]; push_cast
    rw [div_lt_iff₀ (by positivity)]
    calc _ < _ := hlt
      _ = _ := by ring
  have hu := hreg (Finset.filter_subset _ _) hY (by linarith [hcon] : (U.card : ℝ) * β ≤ X.card)
    hYsz
  rw [abs_lt] at hu
  linarith [hu.1]

/-- Lemma 2B (E): restriction of a uniform pair to large subsets. -/
theorem lemma2B_restrict (G : SimpleGraph α) [DecidableRel G.Adj]
    {U V U' V' : Finset α} {γ β s : ℝ} (hreg : G.IsUniform γ U V)
    (hU' : U' ⊆ U) (hV' : V' ⊆ V)
    (hUs : (U.card : ℝ) * s ≤ U'.card) (hVs : (V.card : ℝ) * s ≤ V'.card)
    (hγβs : γ ≤ β * s) (h2γ : 2 * γ ≤ β) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    G.IsUniform β U' V' ∧
      |(G.edgeDensity U' V' : ℝ) - (G.edgeDensity U V : ℝ)| < γ := by
  have hγ : ∀ (W W' X : Finset α), (W.card : ℝ) * s ≤ W'.card → (W'.card : ℝ) * β ≤ X.card →
      (W.card : ℝ) * γ ≤ X.card := by
    intro W W' X hW hX
    have h0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    calc (W.card : ℝ) * γ ≤ W.card * (β * s) := mul_le_mul_of_nonneg_left hγβs h0
      _ = β * (W.card * s) := by ring
      _ ≤ β * W'.card := mul_le_mul_of_nonneg_left hW hβ.le
      _ = W'.card * β := by ring
      _ ≤ X.card := hX
  have hself : ∀ W : Finset α, (W.card : ℝ) * β ≤ W.card := fun W =>
    mul_le_of_le_one_right (Nat.cast_nonneg _) hβ1
  have hd := hreg hU' hV' (hγ U U' U' hUs (hself U')) (hγ V V' V' hVs (hself V'))
  refine ⟨fun X hX Y hY hXs hYs => ?_, hd⟩
  have h := hreg (hX.trans hU') (hY.trans hV') (hγ U U' X hUs hXs) (hγ V V' Y hVs hYs)
  have h3 := abs_sub_le (G.edgeDensity X Y : ℝ) (G.edgeDensity U V : ℝ) (G.edgeDensity U' V' : ℝ)
  rw [abs_sub_comm (G.edgeDensity U V : ℝ)] at h3
  linarith

/-- Canonical `k`-cycles through the parts `W 0, …, W (k-1)` (cyclically). -/
def canonCycles {k : ℕ} (G : SimpleGraph α) (W : Fin k → Finset α) :
    Finset (Fin k → α) := by
  classical
  exact (Fintype.piFinset W).filter fun x => ∀ i, G.Adj (x i) (x (finRotate k i))

theorem mem_canonCycles {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (G : SimpleGraph α) (W : Fin k → Finset α) (x : Fin k → α) :
    x ∈ canonCycles G W ↔ (∀ i, x i ∈ W i) ∧ ∀ i, G.Adj (x i) (x (finRotate k i)) := by
  classical
  unfold canonCycles
  rw [Finset.mem_filter, Fintype.mem_piFinset]

theorem canonCycles_mono {k : ℕ} (G : SimpleGraph α) {W V : Fin k → Finset α}
    (h : ∀ i, W i ⊆ V i) : canonCycles G W ⊆ canonCycles G V := by
  intro x hx
  rw [mem_canonCycles] at hx ⊢
  exact ⟨fun i => h i (hx.1 i), hx.2⟩

/-- Paths `x 0 ∈ Y, x 1, …, x r ∈ Z` with `x t ∈ U t` and consecutive vertices adjacent. -/
def pathSet (G : SimpleGraph α) (U : ℕ → Finset α) (r : ℕ) (Y Z : Finset α) :
    Finset (Fin (r + 1) → α) := by
  classical
  exact (Fintype.piFinset fun t : Fin (r + 1) => U t.val).filter fun x =>
    x 0 ∈ Y ∧ x (Fin.last r) ∈ Z ∧ ∀ t : Fin r, G.Adj (x t.castSucc) (x t.succ)

theorem mem_pathSet (G : SimpleGraph α) (U : ℕ → Finset α) (r : ℕ) (Y Z : Finset α)
    (x : Fin (r + 1) → α) :
    x ∈ pathSet G U r Y Z ↔ (∀ t : Fin (r + 1), x t ∈ U t.val) ∧
      (x 0 ∈ Y ∧ x (Fin.last r) ∈ Z ∧ ∀ t : Fin r, G.Adj (x t.castSucc) (x t.succ)) := by
  classical
  unfold pathSet
  rw [Finset.mem_filter, Fintype.mem_piFinset]

/-- Non-dependent `Fin.cons`. -/
def consF {n : ℕ} (x : α) (tl : Fin n → α) : Fin (n + 1) → α := Fin.cons x tl

@[simp] theorem consF_zero {n : ℕ} (x : α) (tl : Fin n → α) : consF x tl 0 = x := rfl
@[simp] theorem consF_succ {n : ℕ} (x : α) (tl : Fin n → α) (i : Fin n) :
    consF x tl i.succ = tl i := rfl

theorem consF_injective {n : ℕ} (x : α) : Function.Injective (consF (n := n) x) := by
  intro tl tl' h
  funext i
  have := congrFun h i.succ
  simpa using this

/-- Low-degree vertices of `U` towards `V` (the exceptional set of Lemma 2A). -/
def lowDeg (G : SimpleGraph α) [DecidableRel G.Adj] (U V : Finset α) (β : ℝ) : Finset α :=
  U.filter fun x => ((V.filter (G.Adj x)).card : ℝ) < ((G.edgeDensity U V : ℝ) - β) * V.card

theorem lowDeg_card (G : SimpleGraph α) [DecidableRel G.Adj] {U V : Finset α} {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hU : U.Nonempty) (hreg : G.IsUniform β U V) :
    ((lowDeg G U V β).card : ℝ) < β * U.card :=
  lemma2A_few_low_degree G hβ hU hreg (Finset.Subset.refl V)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hβ1)

theorem not_lowDeg (G : SimpleGraph α) [DecidableRel G.Adj] {U V : Finset α} {β : ℝ} {x : α}
    (hxU : x ∈ U) (hx : x ∉ lowDeg G U V β) :
    ((G.edgeDensity U V : ℝ) - β) * V.card ≤ ((V.filter (G.Adj x)).card : ℝ) := by
  by_contra h
  push Not at h
  exact hx (Finset.mem_filter.2 ⟨hxU, h⟩)

theorem pathConst_nonneg {p β : ℝ} (h1 : 0 ≤ p / 2 - β) (h2 : 0 ≤ p - β) (s : ℕ)
    (f : ℕ → Finset α) (n : ℕ) :
    0 ≤ (p / 2 - β) ^ s * (p - β) * (p / 2) ^ 2 * ∏ t ∈ Finset.range n, ((f t).card : ℝ) :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 _) h2) (sq_nonneg _))
    (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

/-- Path counting along a chain of uniform dense pairs (induction on the length). -/
theorem path_count (G : SimpleGraph α) [DecidableRel G.Adj] {p β : ℝ} (hp : 0 < p)
    (hβ : 0 < β) (hβp : β ≤ p / 4) (hp1 : p ≤ 1) :
    ∀ (s : ℕ) (U : ℕ → Finset α), (∀ t ≤ s + 1, (U t).Nonempty) →
      (∀ t ≤ s, G.IsUniform β (U t) (U (t + 1)) ∧ p ≤ (G.edgeDensity (U t) (U (t + 1)) : ℝ)) →
      ∀ Y Z : Finset α, Y ⊆ U 0 → Z ⊆ U (s + 1) →
        ((U 0).card : ℝ) * (p / 2) ≤ Y.card → ((U (s + 1)).card : ℝ) * (p / 2) ≤ Z.card →
        (p / 2 - β) ^ s * (p - β) * (p / 2) ^ 2 * ∏ t ∈ Finset.range (s + 2), ((U t).card : ℝ) ≤
          (pathSet G U (s + 1) Y Z).card := by
  classical
  have hβ1 : β ≤ 1 := by linarith
  have hpb1 : 0 ≤ p / 2 - β := by linarith
  have hpb2 : 0 ≤ p - β := by linarith
  intro s
  induction s with
  | zero =>
    intro U hne hch Y Z hY hZ hYc hZc
    obtain ⟨hu, hd⟩ := hch 0 le_rfl
    simp only [zero_add] at hu hd hZ hZc
    have hU0 : (0 : ℝ) < (U 0).card := by exact_mod_cast (hne 0 (by omega)).card_pos
    have hU1 : (0 : ℝ) < (U 1).card := by exact_mod_cast (hne 1 le_rfl).card_pos
    have hYpos : (0 : ℝ) < Y.card := lt_of_lt_of_le (by positivity) hYc
    have hZpos : (0 : ℝ) < Z.card := lt_of_lt_of_le (by positivity) hZc
    have hYβ : ((U 0).card : ℝ) * β ≤ Y.card :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hU0.le) hYc
    have hZβ : ((U 1).card : ℝ) * β ≤ Z.card :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hU1.le) hZc
    have hu' := hu hY hZ hYβ hZβ
    rw [abs_lt] at hu'
    have hdYZ : p - β < (G.edgeDensity Y Z : ℝ) := by linarith [hu'.1]
    have hcount : ((G.interedges Y Z).card : ℝ) =
        (G.edgeDensity Y Z : ℝ) * ((Y.card : ℝ) * Z.card) := by
      rw [SimpleGraph.edgeDensity_def]; push_cast; field_simp
    have hinj : (G.interedges Y Z).card ≤ (pathSet G U 1 Y Z).card := by
      apply Finset.card_le_card_of_injOn (fun e : α × α => ![e.1, e.2])
      · intro e he
        rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at he
        rw [Finset.mem_coe, mem_pathSet]
        refine ⟨fun t => ?_, ?_, ?_, fun t => ?_⟩
        · fin_cases t
          · exact hY he.1
          · exact hZ he.2.1
        · simpa using he.1
        · simpa using he.2.1
        · fin_cases t; simpa using he.2.2
      · intro e _ e' _ h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp at h0 h1
        exact Prod.ext h0 h1
    calc (p / 2 - β) ^ 0 * (p - β) * (p / 2) ^ 2 * ∏ t ∈ Finset.range (0 + 2), ((U t).card : ℝ)
        = (p - β) * (((U 0).card : ℝ) * (p / 2)) * (((U 1).card : ℝ) * (p / 2)) := by
          simp [Finset.prod_range_succ]; ring
      _ ≤ (p - β) * Y.card * Z.card := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hYc hpb2) hZc (by positivity)
            (by positivity)
      _ ≤ (G.edgeDensity Y Z : ℝ) * ((Y.card : ℝ) * Z.card) := by
          have : (p - β) * Y.card * Z.card = (p - β) * ((Y.card : ℝ) * Z.card) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hdYZ.le (by positivity)
      _ = (G.interedges Y Z).card := hcount.symm
      _ ≤ _ := by exact_mod_cast hinj
  | succ s ih =>
    intro U hne hch Y Z hY hZ hYc hZc
    obtain ⟨hu, hd⟩ := hch 0 (by omega)
    simp only [zero_add] at hu hd
    have hU0ne := hne 0 (by omega)
    have hL := lowDeg_card G hβ hβ1 hU0ne hu
    obtain ⟨good, hgood⟩ : ∃ g : Finset α, g = Y \ lowDeg G (U 0) (U 1) β := ⟨_, rfl⟩
    have hgood_lb : (p / 2 - β) * ((U 0).card : ℝ) ≤ good.card := by
      have h1 : Y.card ≤ (Y \ lowDeg G (U 0) (U 1) β).card + (lowDeg G (U 0) (U 1) β).card :=
        Finset.card_le_card_sdiff_add_card
      have h2 : (Y.card : ℝ) ≤ good.card + (lowDeg G (U 0) (U 1) β).card := by
        rw [hgood]; exact_mod_cast h1
      nlinarith
    let U' : ℕ → Finset α := fun t => U (t + 1)
    have hne' : ∀ t ≤ s + 1, (U' t).Nonempty := fun t ht => hne (t + 1) (by omega)
    have hch' : ∀ t ≤ s, G.IsUniform β (U' t) (U' (t + 1)) ∧
        p ≤ (G.edgeDensity (U' t) (U' (t + 1)) : ℝ) := fun t ht => hch (t + 1) (by omega)
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (p / 2 - β) ^ s * (p - β) * (p / 2) ^ 2 *
        ∏ t ∈ Finset.range (s + 2), ((U' t).card : ℝ) := ⟨_, rfl⟩
    have hCnn : 0 ≤ C := by rw [hC]; exact pathConst_nonneg hpb1 hpb2 s U' (s + 2)
    have hfib : ∀ x ∈ good,
        C ≤ (pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).card := by
      intro x hx
      rw [hgood, Finset.mem_sdiff] at hx
      have hx' := not_lowDeg G (hY hx.1) hx.2
      rw [hC]
      apply ih U' hne' hch' _ Z (Finset.filter_subset _ _) hZ _ hZc
      show ((U 1).card : ℝ) * (p / 2) ≤ _
      have hU1 : (0 : ℝ) ≤ (U 1).card := Nat.cast_nonneg _
      have : ((U 1).card : ℝ) * (p / 2) ≤ ((G.edgeDensity (U 0) (U 1) : ℝ) - β) * (U 1).card := by
        nlinarith [hd]
      linarith
    have hsub : good.biUnion (fun x =>
        (pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).image (consF x)) ⊆
          pathSet G U (s + 1 + 1) Y Z := by
      intro c hc
      obtain ⟨x, hx, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨tl, htl, rfl⟩ := Finset.mem_image.1 hc
      rw [hgood] at hx
      have hxY : x ∈ Y := (Finset.mem_sdiff.1 hx).1
      rw [mem_pathSet] at htl ⊢
      obtain ⟨hmem, h0, hlast, hadj⟩ := htl
      refine ⟨fun t => ?_, by simpa using hxY, ?_, fun t => ?_⟩
      · refine Fin.cases ?_ (fun t' => ?_) t
        · simpa using hY hxY
        · simpa using hmem t'
      · rw [← Fin.succ_last, consF_succ]; exact hlast
      · refine Fin.cases ?_ (fun t' => ?_) t
        · rw [Fin.castSucc_zero, consF_zero, consF_succ]
          exact (Finset.mem_filter.1 h0).2
        · rw [← Fin.succ_castSucc, consF_succ, consF_succ]; exact hadj t'
    have hcardU : (good.biUnion (fun x =>
        (pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).image (consF x))).card =
          ∑ x ∈ good, (pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun x _ =>
          Finset.card_image_of_injective _ (consF_injective x)
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro c hcx hcy
        obtain ⟨tl, -, rfl⟩ := Finset.mem_image.1 hcx
        obtain ⟨tl', -, h⟩ := Finset.mem_image.1 hcy
        have := congrFun h 0
        simp only [consF_zero] at this
        exact hxy this.symm
    have hprod : ∏ t ∈ Finset.range (s + 1 + 2), ((U t).card : ℝ) =
        (∏ t ∈ Finset.range (s + 2), ((U' t).card : ℝ)) * (U 0).card := by
      rw [show s + 1 + 2 = (s + 2) + 1 by ring, Finset.prod_range_succ']
    calc (p / 2 - β) ^ (s + 1) * (p - β) * (p / 2) ^ 2 *
          ∏ t ∈ Finset.range (s + 1 + 2), ((U t).card : ℝ)
        = ((p / 2 - β) * ((U 0).card : ℝ)) * C := by rw [hprod, hC]; ring
      _ ≤ (good.card : ℝ) * C := mul_le_mul_of_nonneg_right hgood_lb hCnn
      _ = ∑ _x ∈ good, C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ good, ((pathSet G U' (s + 1) ((U 1).filter (G.Adj x)) Z).card : ℝ) :=
          Finset.sum_le_sum hfib
      _ = _ := by rw [← Nat.cast_sum, ← hcardU]
      _ ≤ (pathSet G U (s + 1 + 1) Y Z).card := by exact_mod_cast Finset.card_le_card hsub

/-- Lemma 3 (E): counting canonical cycles in a cyclic chain of `β`-uniform pairs of
density `≥ p` (`k = m + 3` parts, `β ≤ p/4`). Constant: `(1/2)(p/2-β)^m (p-β)(p/2)^2`. -/
theorem lemma3_cycle_count (G : SimpleGraph α) [DecidableRel G.Adj] {m : ℕ} {p β : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hβ : 0 < β) (hβp : β ≤ p / 4)
    (W : Fin (m + 3) → Finset α) (hne : ∀ i, (W i).Nonempty)
    (hreg : ∀ i, G.IsUniform β (W i) (W (finRotate (m + 3) i)))
    (hdens : ∀ i, p ≤ (G.edgeDensity (W i) (W (finRotate (m + 3) i)) : ℝ)) :
    (1 / 2) * ((p / 2 - β) ^ m * (p - β) * (p / 2) ^ 2) * ∏ i, ((W i).card : ℝ) ≤
      (canonCycles G W).card := by
  classical
  have hβ1 : β ≤ 1 := by linarith
  have hpb1 : 0 ≤ p / 2 - β := by linarith
  have hpb2 : 0 ≤ p - β := by linarith
  have hrot : ∀ i : Fin (m + 3), finRotate (m + 3) i = i + 1 := fun i => finRotate_apply i
  obtain ⟨U, hUdef⟩ : ∃ U : ℕ → Finset α,
      U = fun t => if h : t + 1 < m + 3 then W ⟨t + 1, h⟩ else ∅ := ⟨_, rfl⟩
  have hUt : ∀ t (h : t + 1 < m + 3), U t = W ⟨t + 1, h⟩ := fun t h => by
    rw [hUdef]; exact dif_pos h
  have hUs : ∀ t : Fin (m + 2), U t.val = W t.succ := fun t => hUt t.val (by omega)
  have hsucc : ∀ t (h : t + 2 < m + 3),
      (⟨t + 1, by omega⟩ : Fin (m + 3)) + 1 = ⟨t + 2, h⟩ := by
    intro t h
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)]
  have hne' : ∀ t ≤ m + 1, (U t).Nonempty := fun t ht => by
    rw [hUt t (by omega)]; exact hne _
  have hch : ∀ t ≤ m, G.IsUniform β (U t) (U (t + 1)) ∧
      p ≤ (G.edgeDensity (U t) (U (t + 1)) : ℝ) := by
    intro t ht
    rw [hUt t (by omega), hUt (t + 1) (by omega)]
    have h1 := hreg ⟨t + 1, by omega⟩
    have h2 := hdens ⟨t + 1, by omega⟩
    rw [hrot, hsucc t (by omega)] at h1 h2
    exact ⟨h1, h2⟩
  have hlast0 : Fin.last (m + 2) + 1 = 0 := Fin.last_add_one _
  have hreg1 : G.IsUniform β (W 0) (W 1) := by
    have := hreg 0; rwa [hrot, zero_add] at this
  have hd1 : p ≤ (G.edgeDensity (W 0) (W 1) : ℝ) := by
    have := hdens 0; rwa [hrot, zero_add] at this
  have hreg2 : G.IsUniform β (W 0) (W (Fin.last (m + 2))) := by
    have := hreg (Fin.last (m + 2)); rw [hrot, hlast0] at this; exact this.symm
  have hd2 : p ≤ (G.edgeDensity (W 0) (W (Fin.last (m + 2))) : ℝ) := by
    have := hdens (Fin.last (m + 2)); rw [hrot, hlast0, SimpleGraph.edgeDensity_comm] at this
    exact this
  have hL1 := lowDeg_card G hβ hβ1 (hne 0) hreg1
  have hL2 := lowDeg_card G hβ hβ1 (hne 0) hreg2
  obtain ⟨good, hgood⟩ : ∃ g : Finset α, g = W 0 \ (lowDeg G (W 0) (W 1) β ∪
      lowDeg G (W 0) (W (Fin.last (m + 2))) β) := ⟨_, rfl⟩
  have hgood_lb : ((W 0).card : ℝ) / 2 ≤ good.card := by
    have h1 := (Finset.card_le_card_sdiff_add_card (s := W 0)
      (t := lowDeg G (W 0) (W 1) β ∪ lowDeg G (W 0) (W (Fin.last (m + 2))) β)).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h2 : ((W 0).card : ℝ) ≤ good.card + (((lowDeg G (W 0) (W 1) β).card : ℝ) +
        (lowDeg G (W 0) (W (Fin.last (m + 2))) β).card) := by
      rw [hgood]; exact_mod_cast h1
    have hb : β * ((W 0).card : ℝ) ≤ (W 0).card / 4 := by
      have : β ≤ 1 / 4 := by linarith
      have : (0 : ℝ) ≤ (W 0).card := Nat.cast_nonneg _
      nlinarith
    linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (p / 2 - β) ^ m * (p - β) * (p / 2) ^ 2 *
      ∏ t ∈ Finset.range (m + 2), ((U t).card : ℝ) := ⟨_, rfl⟩
  have hCnn : 0 ≤ C := by rw [hC]; exact pathConst_nonneg hpb1 hpb2 m U (m + 2)
  have hU0 : U 0 = W 1 := by rw [hUt 0 (by omega)]; rfl
  have hUl : U (m + 1) = W (Fin.last (m + 2)) := by rw [hUt (m + 1) (by omega)]; rfl
  have hfib : ∀ x ∈ good, C ≤ (pathSet G U (m + 1) ((U 0).filter (G.Adj x))
      ((U (m + 1)).filter (G.Adj x))).card := by
    intro x hx
    rw [hgood, Finset.mem_sdiff, Finset.mem_union, not_or] at hx
    have h1 := not_lowDeg G hx.1 hx.2.1
    have h2 := not_lowDeg G hx.1 hx.2.2
    rw [hC]
    apply path_count G hp hβ hβp hp1 m U hne' hch _ _ (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    · rw [hU0]
      have : 0 ≤ ((W 1).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [hUl]
      have : 0 ≤ ((W (Fin.last (m + 2))).card : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hsub : good.biUnion (fun x => (pathSet G U (m + 1) ((U 0).filter (G.Adj x))
      ((U (m + 1)).filter (G.Adj x))).image (consF x)) ⊆ canonCycles G W := by
    intro c hc
    obtain ⟨x, hx, hc⟩ := Finset.mem_biUnion.1 hc
    obtain ⟨tl, htl, rfl⟩ := Finset.mem_image.1 hc
    rw [hgood] at hx
    have hxW : x ∈ W 0 := (Finset.mem_sdiff.1 hx).1
    rw [mem_pathSet] at htl
    obtain ⟨hmem, h0, hlast, hadj⟩ := htl
    rw [hU0] at h0
    rw [hUl] at hlast
    rw [mem_canonCycles]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun t => ?_) i
      · simpa using hxW
      · rw [consF_succ, ← hUs t]; exact hmem t
    · rw [hrot]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hlast0, consF_zero, ← Fin.succ_last, consF_succ]
        exact ((Finset.mem_filter.1 hlast).2).symm
      · rw [Fin.coeSucc_eq_succ, consF_succ]
        refine Fin.cases ?_ (fun j' => ?_) j
        · rw [Fin.castSucc_zero, consF_zero]
          exact (Finset.mem_filter.1 h0).2
        · rw [← Fin.succ_castSucc, consF_succ]; exact hadj j'
  have hcardU : (good.biUnion (fun x => (pathSet G U (m + 1) ((U 0).filter (G.Adj x))
      ((U (m + 1)).filter (G.Adj x))).image (consF x))).card = ∑ x ∈ good, (pathSet G U (m + 1)
      ((U 0).filter (G.Adj x)) ((U (m + 1)).filter (G.Adj x))).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun x _ =>
        Finset.card_image_of_injective _ (consF_injective x)
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro c hcx hcy
      obtain ⟨tl, -, rfl⟩ := Finset.mem_image.1 hcx
      obtain ⟨tl', -, h⟩ := Finset.mem_image.1 hcy
      have := congrFun h 0
      simp only [consF_zero] at this
      exact hxy this.symm
  have hprod : ∏ i, ((W i).card : ℝ) =
      (W 0).card * ∏ t ∈ Finset.range (m + 2), ((U t).card : ℝ) := by
    rw [Fin.prod_univ_succ, ← Fin.prod_univ_eq_prod_range (fun t => ((U t).card : ℝ)) (m + 2)]
    congr 1
    exact Finset.prod_congr rfl fun t _ => by rw [hUs t]
  calc (1 / 2) * ((p / 2 - β) ^ m * (p - β) * (p / 2) ^ 2) * ∏ i, ((W i).card : ℝ)
      = ((W 0).card / 2 : ℝ) * C := by rw [hprod, hC]; ring
    _ ≤ (good.card : ℝ) * C := mul_le_mul_of_nonneg_right hgood_lb hCnn
    _ = ∑ _x ∈ good, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ good, ((pathSet G U (m + 1) ((U 0).filter (G.Adj x))
          ((U (m + 1)).filter (G.Adj x))).card : ℝ) := Finset.sum_le_sum hfib
    _ = _ := by rw [← Nat.cast_sum, ← hcardU]
    _ ≤ (canonCycles G W).card := by exact_mod_cast Finset.card_le_card hsub

end Graph

/-- Part-size lower bound for an equipartition of `univ` (cf. Mathlib's private `card_bound`). -/
theorem part_card_lb {α : Type*} [Fintype α] [DecidableEq α]
    {P : Finpartition (Finset.univ : Finset α)} (hP : P.IsEquipartition) {U : Finset α}
    (hU : U ∈ P.parts) : (Fintype.card α : ℝ) / (2 * P.parts.card) ≤ U.card := by
  have ht : 0 < P.parts.card := Finset.card_pos.2 ⟨U, hU⟩
  have htv : P.parts.card ≤ Fintype.card α := by simpa using P.card_parts_le_card
  have h1 := hP.average_le_card_part hU
  rw [Finset.card_univ] at h1
  have h2 : Fintype.card α < 2 * P.parts.card * (Fintype.card α / P.parts.card) := by
    have hq : 1 ≤ Fintype.card α / P.parts.card := (Nat.one_le_div_iff ht).2 htv
    have e1 := Nat.mod_add_div (Fintype.card α) P.parts.card
    have e2 := Nat.mod_lt (Fintype.card α) ht
    nlinarith
  have htR : (0 : ℝ) < P.parts.card := by exact_mod_cast ht
  rw [div_le_iff₀ (by positivity)]
  have h2' : (Fintype.card α : ℝ) < 2 * P.parts.card * ((Fintype.card α / P.parts.card : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h3 : ((Fintype.card α / P.parts.card : ℕ) : ℝ) ≤ U.card := by exact_mod_cast h1
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Lemma 4 (H): canonical-cycle removal for `k = m + 3` parts covering the vertex set;
the constant `δ` depends only on `(m, κ)`. -/
theorem lemma4_cycle_removal {m : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      (V : Fin (m + 3) → Finset α) (N : ℕ), 1 ≤ N → (∀ i, (V i).card = N) →
      Pairwise (fun i j => Disjoint (V i) (V j)) → (∀ x, ∃ i, x ∈ V i) →
      ((canonCycles G V).card : ℝ) ≤ δ * (N : ℝ) ^ (m + 3) →
      ∃ E : Finset (Sym2 α), (E.card : ℝ) ≤ κ * (N : ℝ) ^ 2 ∧
        ∀ x ∈ canonCycles G V, ∃ i, s(x i, x (finRotate (m + 3) i)) ∈ E := by
  have hkR : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 3)
  obtain ⟨kR, hkRdef⟩ : ∃ kR : ℝ, kR = ((m + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hkRdef] at hkR hk1
  obtain ⟨κ', hκ'def⟩ : ∃ κ' : ℝ, κ' = min κ 1 := ⟨_, rfl⟩
  have hκ'0 : 0 < κ' := by rw [hκ'def]; exact lt_min hκ one_pos
  have hκ'1 : κ' ≤ 1 := by rw [hκ'def]; exact min_le_right _ _
  have hκ'κ : κ' ≤ κ := by rw [hκ'def]; exact min_le_left _ _
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = κ' / (16 * kR ^ 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = κ' / (16 * kR ^ 3) := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = κ' / (4 * kR ^ 2) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = θ * s / 16 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hk2 : (1 : ℝ) ≤ kR ^ 2 := one_le_pow₀ hk1
  have hk3 : (1 : ℝ) ≤ kR ^ 3 := one_le_pow₀ hk1
  have hθ1 : θ ≤ 1 / 16 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]; nlinarith
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌈4 / ε'⌉₊ := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl]; exact Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [Nat.ceil_eq_zero] at h; have : (0 : ℝ) < 4 / ε' := by positivity
      linarith)
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = SzemerediRegularity.bound γ l := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; exact SzemerediRegularity.bound_pos _ _
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT0
  -- counting-lemma parameters
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = θ / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = p / 4 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hp1 : p ≤ 1 := by rw [hp]; linarith
  have hβ1 : β ≤ 1 := by rw [hβ]; linarith
  have hγβs : γ ≤ β * s := by rw [hγ, hβ, hp]; nlinarith
  have h2γ : 2 * γ ≤ β := by rw [hγ, hβ, hp]; nlinarith
  have hγθ : γ ≤ θ / 2 := by rw [hγ]; nlinarith
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = (1 / 2) * ((p / 2 - β) ^ m * (p - β) * (p / 2) ^ 2) :=
    ⟨_, rfl⟩
  have hc3pos : 0 < c3 := by
    have h1 : 0 < p / 2 - β := by rw [hβ]; linarith
    have h2 : 0 < p - β := by rw [hβ]; linarith
    rw [hc3]; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = c3 * (s * kR / (2 * T)) ^ (m + 3) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  refine ⟨min (lam / 2) (1 / (2 * (l : ℝ) ^ (m + 3))), by positivity, ?_⟩
  intro α _ _ G V N hN hV hdisj hcov hcyc
  classical
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- `card α = k N`
  have hcardα : Fintype.card α = (m + 3) * N := by
    have huniv : (Finset.univ : Finset α) = Finset.univ.biUnion V := by
      ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]; exact hcov x
    rw [← Finset.card_univ, huniv, Finset.card_biUnion (fun i _ j _ hij => hdisj hij)]
    simp [hV]
  have hvR : (Fintype.card α : ℝ) = kR * N := by rw [hcardα, hkRdef]; push_cast; ring
  by_cases hsmallN : (m + 3) * N < l
  · -- too few vertices: there are no canonical cycles at all
    refine ⟨∅, by simp; positivity, fun x hx => ?_⟩
    exfalso
    have hNl : (N : ℝ) < l := by
      have : N < l := lt_of_le_of_lt (Nat.le_mul_of_pos_left N (by omega)) hsmallN
      exact_mod_cast this
    have hpow : (N : ℝ) ^ (m + 3) < (l : ℝ) ^ (m + 3) :=
      pow_lt_pow_left₀ hNl (by positivity) (by omega)
    have h1 : ((canonCycles G V).card : ℝ) < 1 := by
      calc ((canonCycles G V).card : ℝ) ≤ min (lam / 2) (1 / (2 * (l : ℝ) ^ (m + 3))) *
            (N : ℝ) ^ (m + 3) := hcyc
        _ ≤ (1 / (2 * (l : ℝ) ^ (m + 3))) * (N : ℝ) ^ (m + 3) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ < 1 := by
            have hl0 : (0 : ℝ) < (l : ℝ) ^ (m + 3) := by positivity
            rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    have h0 : (canonCycles G V).card = 0 := by
      have : (canonCycles G V).card < 1 := by exact_mod_cast h1
      omega
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hx
    exact absurd hx (Finset.notMem_empty _)
  push Not at hsmallN
  have : Nonempty α := Fintype.card_pos_iff.1 (by rw [hcardα]; positivity)
  obtain ⟨P, hPeq, hPl, hPT, hPu⟩ :=
    szemeredi_regularity G hγ0 (by rw [hcardα]; exact hsmallN : l ≤ Fintype.card α)
  rw [← hT] at hPT
  have hPl' : 4 / ε' ≤ (P.parts.card : ℝ) := by
    calc 4 / ε' ≤ (l : ℝ) := by rw [hl]; exact Nat.le_ceil _
      _ ≤ P.parts.card := by exact_mod_cast hPl
  -- vertices in small slices
  obtain ⟨small, hsmall⟩ : ∃ S : Finset α, S = P.parts.biUnion fun U =>
      (Finset.univ : Finset (Fin (m + 3))).biUnion fun i =>
        (U ∩ V i).filter fun _ => ((U ∩ V i).card : ℝ) < s * U.card := ⟨_, rfl⟩
  have hsmall_card : (small.card : ℝ) ≤ kR * s * Fintype.card α := by
    have h1 : small.card ≤ ∑ U ∈ P.parts, ∑ i : Fin (m + 3),
        ((U ∩ V i).filter fun _ => ((U ∩ V i).card : ℝ) < s * U.card).card := by
      rw [hsmall]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun U _ => Finset.card_biUnion_le)
    have h2 : ∀ U ∈ P.parts, ∀ i : Fin (m + 3),
        (((U ∩ V i).filter fun _ => ((U ∩ V i).card : ℝ) < s * U.card).card : ℝ) ≤ s * U.card := by
      intro U _ i
      by_cases hc : ((U ∩ V i).card : ℝ) < s * U.card
      · rw [Finset.filter_true_of_mem (fun _ _ => hc)]; exact hc.le
      · rw [Finset.filter_false_of_mem (fun _ _ => hc)]; simp; positivity
    calc (small.card : ℝ) ≤ ∑ U ∈ P.parts, ∑ i : Fin (m + 3),
          (((U ∩ V i).filter fun _ => ((U ∩ V i).card : ℝ) < s * U.card).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ U ∈ P.parts, ∑ _i : Fin (m + 3), s * (U.card : ℝ) :=
          Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun i _ => h2 U hU i
      _ = kR * s * ∑ U ∈ P.parts, (U.card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hkRdef]; ring
      _ = kR * s * Fintype.card α := by
          rw [← Nat.cast_sum, P.sum_card_parts, Finset.card_univ]
  -- the "good" ordered pairs
  let Good : α → α → Prop := fun x y => x ∉ small ∧ y ∉ small ∧ P.part x ≠ P.part y ∧
    G.IsUniform γ (P.part x) (P.part y) ∧ θ ≤ (G.edgeDensity (P.part x) (P.part y) : ℝ)
  obtain ⟨B, hB⟩ : ∃ B : Finset (α × α), B = (Finset.univ ×ˢ Finset.univ).filter
      fun e => G.Adj e.1 e.2 ∧ ¬ Good e.1 e.2 := ⟨_, rfl⟩
  have hpartmem : ∀ x : α, P.part x ∈ P.parts := fun x => P.part_mem.2 (Finset.mem_univ x)
  have hmempart : ∀ x : α, x ∈ P.part x := fun x => P.mem_part (Finset.mem_univ x)
  obtain ⟨X1, hX1d⟩ : ∃ X : Finset (α × α),
      X = (P.nonUniforms G γ).biUnion fun UV => UV.1 ×ˢ UV.2 := ⟨_, rfl⟩
  obtain ⟨X2, hX2d⟩ : ∃ X : Finset (α × α), X = P.parts.biUnion Finset.offDiag := ⟨_, rfl⟩
  obtain ⟨X3, hX3d⟩ : ∃ X : Finset (α × α),
      X = (P.sparsePairs G θ).biUnion fun UV => G.interedges UV.1 UV.2 := ⟨_, rfl⟩
  obtain ⟨X4, hX4d⟩ : ∃ X : Finset (α × α), X = small ×ˢ Finset.univ := ⟨_, rfl⟩
  obtain ⟨X5, hX5d⟩ : ∃ X : Finset (α × α), X = Finset.univ ×ˢ small := ⟨_, rfl⟩
  have hBsub : B ⊆ X1 ∪ X2 ∪ X3 ∪ (X4 ∪ X5) := by
    rw [hX1d, hX2d, hX3d, hX4d, hX5d]
    rintro ⟨x, y⟩ he
    rw [hB, Finset.mem_filter] at he
    obtain ⟨-, hadj, hng⟩ := he
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and]
    by_cases hxs : x ∈ small
    · exact Or.inr (Or.inl hxs)
    by_cases hys : y ∈ small
    · exact Or.inr (Or.inr hys)
    by_cases hUV : P.part x = P.part y
    · refine Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨P.part x, hpartmem x, ?_⟩)))
      rw [Finset.mem_offDiag]
      exact ⟨hmempart x, hUV ▸ hmempart y, G.ne_of_adj hadj⟩
    by_cases hu : G.IsUniform γ (P.part x) (P.part y)
    · have hd : (G.edgeDensity (P.part x) (P.part y) : ℝ) < θ := by
        by_contra hd; push Not at hd; exact hng ⟨hxs, hys, hUV, hu, hd⟩
      refine Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨(P.part x, P.part y), ?_, ?_⟩))
      · rw [Finpartition.mk_mem_sparsePairs]
        exact ⟨hpartmem x, hpartmem y, hUV, hd⟩
      · rw [SimpleGraph.mem_interedges_iff]; exact ⟨hmempart x, hmempart y, hadj⟩
    · refine Or.inl (Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨(P.part x, P.part y), ?_, ?_⟩)))
      · rw [Finpartition.mk_mem_nonUniforms]
        exact ⟨hpartmem x, hpartmem y, hUV, hu⟩
      · exact Finset.mem_product.2 ⟨hmempart x, hmempart y⟩
  have hX1 : (X1.card : ℝ) < 4 * γ * (Fintype.card α : ℝ) ^ 2 := by
    have := hPeq.sum_nonUniforms_lt (G := G) Finset.univ_nonempty hγ0 hPu
    rw [Finset.card_univ] at this
    rw [hX1d]; exact this
  have hX2 : (X2.card : ℝ) ≤ ε' / 2 * (Fintype.card α : ℝ) ^ 2 := by
    have := hPeq.card_biUnion_offDiag_le hε'0 hPl'
    rw [Finset.card_univ] at this
    rw [hX2d]; exact this
  have hX3 : (X3.card : ℝ) ≤ 4 * θ * (Fintype.card α : ℝ) ^ 2 := by
    have := hPeq.card_interedges_sparsePairs_le (G := G) hθ0.le
    rw [Finset.card_univ] at this
    rw [hX3d]; exact this
  have hX4 : (X4.card : ℝ) = small.card * Fintype.card α := by
    rw [hX4d, Finset.card_product, Finset.card_univ]; push_cast; ring
  have hX5 : (X5.card : ℝ) = small.card * Fintype.card α := by
    rw [hX5d, Finset.card_product, Finset.card_univ]; push_cast; ring
  have hBcard : (B.card : ℝ) ≤ (4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) *
      (Fintype.card α : ℝ) ^ 2 := by
    have h1 := Finset.card_le_card hBsub
    have u1 := Finset.card_union_le (X1 ∪ X2 ∪ X3) (X4 ∪ X5)
    have u2 := Finset.card_union_le (X1 ∪ X2) X3
    have u3 := Finset.card_union_le X1 X2
    have u4 := Finset.card_union_le X4 X5
    have h3 : (B.card : ℝ) ≤ X1.card + X2.card + X3.card + (X4.card + X5.card) := by
      have : B.card ≤ X1.card + X2.card + X3.card + (X4.card + X5.card) := by omega
      exact_mod_cast this
    rw [hX4, hX5] at h3
    have hv0 : (0 : ℝ) ≤ Fintype.card α := Nat.cast_nonneg _
    have h4 : (small.card : ℝ) * Fintype.card α ≤ kR * s * Fintype.card α * Fintype.card α :=
      mul_le_mul_of_nonneg_right hsmall_card hv0
    nlinarith
  obtain ⟨E, hE⟩ : ∃ E : Finset (Sym2 α), E = B.image fun e => s(e.1, e.2) := ⟨_, rfl⟩
  refine ⟨E, ?_, ?_⟩
  · have h1 : (E.card : ℝ) ≤ B.card := by rw [hE]; exact_mod_cast Finset.card_image_le
    have h2 : (4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) * kR ^ 2 ≤ κ' := by
      have e1 : 4 * θ * kR ^ 2 = κ' / 4 := by rw [hθ]; field_simp; ring
      have e2 : ε' / 2 * kR ^ 2 = κ' / 8 := by rw [hε']; field_simp; ring
      have e3 : 2 * kR * s * kR ^ 2 = κ' / 8 := by rw [hs]; field_simp; ring
      have e4 : 4 * γ * kR ^ 2 = κ' / 64 * s := by rw [hγ, hθ]; field_simp; ring
      have e5 : (4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) * kR ^ 2 =
          4 * γ * kR ^ 2 + ε' / 2 * kR ^ 2 + 4 * θ * kR ^ 2 + 2 * kR * s * kR ^ 2 := by ring
      rw [e5, e1, e2, e3, e4]
      have : κ' / 64 * s ≤ κ' / 64 := mul_le_of_le_one_right (by positivity) hs1
      linarith
    calc (E.card : ℝ) ≤ B.card := h1
      _ ≤ (4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) * (Fintype.card α : ℝ) ^ 2 := hBcard
      _ = ((4 * γ + ε' / 2 + 4 * θ + 2 * kR * s) * kR ^ 2) * (N : ℝ) ^ 2 := by rw [hvR]; ring
      _ ≤ κ' * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ κ * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hκ'κ (by positivity)
  · intro x hx
    by_contra hno
    push Not at hno
    rw [mem_canonCycles] at hx
    obtain ⟨hxV, hxadj⟩ := hx
    have hGood : ∀ i, Good (x i) (x (finRotate (m + 3) i)) := by
      intro i
      by_contra hg
      apply hno i
      rw [hE]
      refine Finset.mem_image.2 ⟨(x i, x (finRotate (m + 3) i)), ?_, rfl⟩
      rw [hB, Finset.mem_filter]
      exact ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hxadj i, hg⟩
    let W : Fin (m + 3) → Finset α := fun i => P.part (x i) ∩ V i
    have hWx : ∀ i, x i ∈ W i := fun i => Finset.mem_inter.2 ⟨hmempart _, hxV i⟩
    have hWsize : ∀ i, ((P.part (x i)).card : ℝ) * s ≤ (W i).card := by
      intro i
      by_contra hc
      push Not at hc
      apply (hGood i).1
      rw [hsmall]
      refine Finset.mem_biUnion.2 ⟨P.part (x i), hpartmem _, Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hWx i, ?_⟩⟩⟩
      linarith
    have h2B : ∀ i, G.IsUniform β (W i) (W (finRotate (m + 3) i)) ∧
        p ≤ (G.edgeDensity (W i) (W (finRotate (m + 3) i)) : ℝ) := by
      intro i
      obtain ⟨-, -, -, hu, hd⟩ := hGood i
      obtain ⟨hu', hd'⟩ := lemma2B_restrict G hu Finset.inter_subset_left
        Finset.inter_subset_left (hWsize i) (hWsize _) hγβs h2γ hβ0 hβ1
      refine ⟨hu', ?_⟩
      rw [abs_lt] at hd'
      rw [hp]; linarith [hd'.1]
    have hcount := lemma3_cycle_count G hp0 hp1 hβ0 (le_of_eq hβ) W
      (fun i => ⟨x i, hWx i⟩) (fun i => (h2B i).1) (fun i => (h2B i).2)
    rw [← hc3] at hcount
    have hWlb : ∀ i, s * kR * N / (2 * T) ≤ ((W i).card : ℝ) := by
      intro i
      have h1 := part_card_lb hPeq (hpartmem (x i))
      rw [hvR] at h1
      have hPT' : (P.parts.card : ℝ) ≤ T := by exact_mod_cast hPT
      have hPpos : (0 : ℝ) < P.parts.card := by
        exact_mod_cast Finset.card_pos.2 ⟨_, hpartmem (x i)⟩
      have h3 : kR * N / (2 * T) ≤ kR * N / (2 * P.parts.card) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      calc s * kR * N / (2 * T) = s * (kR * N / (2 * T)) := by ring
        _ ≤ s * ((P.part (x i)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (h3.trans h1) hs0.le
        _ = ((P.part (x i)).card : ℝ) * s := by ring
        _ ≤ (W i).card := hWsize i
    have hprod : (s * kR * N / (2 * T)) ^ (m + 3) ≤ ∏ i, ((W i).card : ℝ) := by
      calc (s * kR * N / (2 * T)) ^ (m + 3) = ∏ _i : Fin (m + 3), (s * kR * N / (2 * T)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i, ((W i).card : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hWlb i
    have hfin : lam * (N : ℝ) ^ (m + 3) ≤ lam / 2 * (N : ℝ) ^ (m + 3) := by
      calc lam * (N : ℝ) ^ (m + 3) = c3 * (s * kR * N / (2 * T)) ^ (m + 3) := by
            rw [hlam]; rw [show s * kR * N / (2 * T) = (s * kR / (2 * T)) * N by ring, mul_pow]
            ring
        _ ≤ c3 * ∏ i, ((W i).card : ℝ) := mul_le_mul_of_nonneg_left hprod hc3pos.le
        _ ≤ (canonCycles G W).card := hcount
        _ ≤ (canonCycles G V).card := by
            exact_mod_cast Finset.card_le_card (canonCycles_mono G fun i => Finset.inter_subset_right)
        _ ≤ min (lam / 2) (1 / (2 * (l : ℝ) ^ (m + 3))) * (N : ℝ) ^ (m + 3) := hcyc
        _ ≤ lam / 2 * (N : ℝ) ^ (m + 3) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    have hNpow : (0 : ℝ) < (N : ℝ) ^ (m + 3) := by positivity
    nlinarith

/-- Number of solutions of `a 0 + ⋯ + a (j-1) = b` with all `a i ∈ A`, in `ZMod N`. -/
def solCount (N j : ℕ) [NeZero N] (A : Finset (ZMod N)) (b : ZMod N) : ℕ :=
  ((Fintype.piFinset fun _ : Fin j => A).filter fun a => ∑ i, a i = b).card

/-! ### Lemma 5 infrastructure: the cyclic `j`-partite graph of the equation -/

section Lemma5

variable {N : ℕ} [NeZero N]

theorem rot_eq (m : ℕ) (i : Fin (m + 3)) : finRotate (m + 3) i = i + 1 :=
  finRotate_apply i

theorem fin_add_one_ne (m : ℕ) (i : Fin (m + 3)) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin (m + 3)) = 0 := by
    have : i + 1 = i + 0 := by rw [add_zero]; exact h
    exact add_left_cancel this
  have := congrArg Fin.val h1
  simp at this

theorem fin_add_two_ne (m : ℕ) (i : Fin (m + 3)) : i + 1 + 1 ≠ i := by
  intro h
  have h2 : (1 : Fin (m + 3)) + 1 = 2 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one, Fin.val_two]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (2 : Fin (m + 3)) = 0 := by
    have : i + 2 = i + 0 := by
      rw [add_zero, ← h2, ← add_assoc]; exact h
    exact add_left_cancel this
  have := congrArg Fin.val h1
  rw [Fin.val_two, Fin.val_zero] at this
  omega

/-- Shift constant: `b` on the wrap-around edge `last → 0`, else `0`. -/
def wrapC (m : ℕ) (b : ZMod N) (i : Fin (m + 3)) : ZMod N :=
  if i = Fin.last (m + 2) then b else 0

/-- Oriented relation: `(i,x) → (i+1,y)` labelled `y - x + wrapC i ∈ A`. -/
def cycRel (m : ℕ) (A : Finset (ZMod N)) (b : ZMod N) (u v : Fin (m + 3) × ZMod N) : Prop :=
  v.1 = u.1 + 1 ∧ v.2 - u.2 + wrapC m b u.1 ∈ A

def cycGraph (m : ℕ) (A : Finset (ZMod N)) (b : ZMod N) : SimpleGraph (Fin (m + 3) × ZMod N) :=
  SimpleGraph.fromRel (cycRel m A b)

def cpart (N : ℕ) [NeZero N] (m : ℕ) (i : Fin (m + 3)) : Finset (Fin (m + 3) × ZMod N) :=
  Finset.univ.filter fun u => u.1 = i

theorem cpart_card (m : ℕ) (i : Fin (m + 3)) : (cpart N m i).card = N := by
  have : cpart N m i = (Finset.univ : Finset (ZMod N)).map
      ⟨fun x => (i, x), fun x y h => (Prod.mk.inj h).2⟩ := by
    ext u
    simp only [cpart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨u.2, by rw [← h]; rfl⟩
    · rintro ⟨x, rfl⟩; rfl
  rw [this, Finset.card_map, Finset.card_univ, ZMod.card]

theorem cpart_disj (m : ℕ) : Pairwise fun i j => Disjoint (cpart N m i) (cpart N m j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [cpart, Finset.mem_filter] at hu hu'
  exact hij (hu.2.symm.trans hu'.2)

/-- A canonical cycle of `cycGraph` has `x i = (i, _)` and labels in `A`. -/
theorem cyc_props {m : ℕ} {A : Finset (ZMod N)} {b : ZMod N} {x : Fin (m + 3) → Fin (m + 3) × ZMod N}
    (hx : x ∈ canonCycles (cycGraph m A b) (cpart N m)) :
    (∀ i, (x i).1 = i) ∧ ∀ i, (x (i + 1)).2 - (x i).2 + wrapC m b i ∈ A := by
  rw [mem_canonCycles] at hx
  have h1 : ∀ i, (x i).1 = i := fun i => by
    have := hx.1 i
    simp only [cpart, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  refine ⟨h1, fun i => ?_⟩
  have hadj := hx.2 i
  rw [rot_eq] at hadj
  simp only [cycGraph, SimpleGraph.fromRel_adj, cycRel] at hadj
  rcases hadj.2 with ⟨-, h⟩ | ⟨h, -⟩
  · rw [h1 i] at h; exact h
  · exfalso
    rw [h1, h1] at h
    exact fin_add_two_ne m i h.symm

theorem ccount_le (m : ℕ) (A : Finset (ZMod N)) (b : ZMod N) :
    (canonCycles (cycGraph m A b) (cpart N m)).card ≤ N * solCount N (m + 3) A b := by
  classical
  let φ : (Fin (m + 3) → Fin (m + 3) × ZMod N) → ZMod N × (Fin (m + 3) → ZMod N) :=
    fun x => ((x 0).2, fun i => (x (i + 1)).2 - (x i).2 + wrapC m b i)
  have hsumw : ∑ i : Fin (m + 3), wrapC m b i = b := by
    simp [wrapC]
  have hshift : ∀ f : Fin (m + 3) → ZMod N, ∑ i, f (i + 1) = ∑ i, f i := fun f =>
    Equiv.sum_comp (Equiv.addRight 1) f
  calc (canonCycles (cycGraph m A b) (cpart N m)).card
      ≤ ((Finset.univ : Finset (ZMod N)) ×ˢ
          ((Fintype.piFinset fun _ : Fin (m + 3) => A).filter fun a => ∑ i, a i = b)).card := by
        apply Finset.card_le_card_of_injOn φ
        · intro x hx
          obtain ⟨h1, h2⟩ := cyc_props hx
          refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
          · exact Fintype.mem_piFinset.2 h2
          · show ∑ i, ((x (i + 1)).2 - (x i).2 + wrapC m b i) = b
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              hshift (fun i => (x i).2), sub_self, zero_add, hsumw]
        · intro x hx x' hx' he
          obtain ⟨h1, -⟩ := cyc_props hx
          obtain ⟨h1', -⟩ := cyc_props hx'
          have he1 : (x 0).2 = (x' 0).2 := congrArg Prod.fst he
          have he2 : ∀ i, (x (i + 1)).2 - (x i).2 + wrapC m b i =
              (x' (i + 1)).2 - (x' i).2 + wrapC m b i := fun i => congrFun (congrArg Prod.snd he) i
          have hall : ∀ i : Fin (m + 3), (x i).2 = (x' i).2 := by
            intro i
            induction i using Fin.induction with
            | zero => exact he1
            | succ i ih =>
              have := he2 i.castSucc
              rw [Fin.coeSucc_eq_succ] at this
              rw [ih] at this
              linear_combination this
          funext i
          exact Prod.ext ((h1 i).trans (h1' i).symm) (hall i)
    _ = N * solCount N (m + 3) A b := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card]; rfl

/-- Edges of the matching with position `i`, label `a`, start `x`. -/
def cedge (m : ℕ) (b : ZMod N) (i : Fin (m + 3)) (a x : ZMod N) :
    Sym2 (Fin (m + 3) × ZMod N) :=
  s((i, x), (i + 1, x + a - wrapC m b i))

theorem cedge_inj {m : ℕ} {b : ZMod N} {i i' : Fin (m + 3)} {a a' x x' : ZMod N}
    (h : cedge m b i a x = cedge m b i' a' x') : i = i' ∧ a = a' ∧ x = x' := by
  unfold cedge at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rfl, by linear_combination h2.2, rfl⟩
  · simp only [Prod.mk.injEq] at h1 h2
    exfalso
    apply fin_add_two_ne m i'
    rw [← h1.1]; exact h2.1

theorem exists_potential (m : ℕ) (b : ZMod N) (a : Fin (m + 3) → ZMod N)
    (hsum : ∑ i, a i = b) :
    ∃ z : Fin (m + 3) → ZMod N, ∀ i, z (i + 1) - z i + wrapC m b i = a i := by
  classical
  let a' : ℕ → ZMod N := fun l => if h : l < m + 3 then a ⟨l, h⟩ else 0
  have ha' : ∀ i : Fin (m + 3), a' i.val = a i := fun i => by simp [a', i.isLt]
  refine ⟨fun i => ∑ l ∈ Finset.range i.val, a' l, fun i => ?_⟩
  by_cases hi : i = Fin.last (m + 2)
  · subst hi
    have hs : ∑ l ∈ Finset.range (m + 3), a' l = b := by
      rw [← hsum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => ha' i
    rw [Finset.sum_range_succ] at hs
    have hl : a' (m + 2) = a (Fin.last (m + 2)) := ha' (Fin.last (m + 2))
    rw [hl] at hs
    have hw : wrapC m b (Fin.last (m + 2)) = b := if_pos rfl
    rw [hw]
    simp only [Fin.last_add_one, Fin.val_zero, Finset.range_zero, Finset.sum_empty, Fin.val_last]
    linear_combination -hs
  · have hlt : i < Fin.last (m + 2) := lt_of_le_of_ne (Fin.le_last i) hi
    have hval : (i + 1).val = i.val + 1 := Fin.val_add_one_of_lt hlt
    simp only [hval, Finset.sum_range_succ, wrapC, if_neg hi, ha']
    ring

end Lemma5

/-- Lemma 5 (E from 4): arithmetic removal for one equation in `ZMod N`. -/
theorem lemma5_arith_removal {j : ℕ} (hj : 3 ≤ j) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N] (b : ZMod N) (A : Finset (ZMod N)),
      (solCount N j A b : ℝ) ≤ δ * (N : ℝ) ^ (j - 1) →
      ∃ D ⊆ A, (D.card : ℝ) ≤ η * N ∧ solCount N j (A \ D) b = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 3 := ⟨j - 3, by omega⟩
  have hjR : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  obtain ⟨δ, hδ, h4⟩ := lemma4_cycle_removal (m := m)
    (κ := η / ((m + 3 : ℕ) : ℝ)) (by positivity)
  refine ⟨δ, hδ, fun N _ b A hA => ?_⟩
  classical
  have hNR : (0 : ℝ) < N := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    positivity
  have hcyc : ((canonCycles (cycGraph m A b) (cpart N m)).card : ℝ) ≤ δ * (N : ℝ) ^ (m + 3) := by
    have h := ccount_le m A b
    calc ((canonCycles (cycGraph m A b) (cpart N m)).card : ℝ)
        ≤ N * (solCount N (m + 3) A b : ℝ) := by exact_mod_cast h
      _ ≤ N * (δ * (N : ℝ) ^ (m + 3 - 1)) := mul_le_mul_of_nonneg_left hA hNR.le
      _ = δ * (N : ℝ) ^ (m + 3) := by rw [show m + 3 - 1 = m + 2 by omega]; ring
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  obtain ⟨E, hEcard, hE⟩ := h4 (Fin (m + 3) × ZMod N) (cycGraph m A b) (cpart N m) N hN1
    (cpart_card m) (cpart_disj m) (fun u => ⟨u.1, by simp [cpart]⟩) hcyc
  -- matchings and their deleted-edge counts
  let M : Fin (m + 3) → ZMod N → Finset (Sym2 (Fin (m + 3) × ZMod N)) :=
    fun i a => Finset.univ.image (cedge m b i a)
  let cnt : Fin (m + 3) → ZMod N → ℕ := fun i a => (E.filter fun e => e ∈ M i a).card
  have hsumE : ∑ i, ∑ a ∈ A, cnt i a ≤ E.card := by
    rw [← Finset.sum_product']
    rw [← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro e he
      obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 he
      exact (Finset.mem_filter.1 hp).1
    · intro p _ q _ hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro e hep heq
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hep).2
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (Finset.mem_filter.1 heq).2
      obtain ⟨h1, h2, -⟩ := cedge_inj hy
      exact hpq (Prod.ext h1.symm h2.symm)
  set jR : ℝ := ((m + 3 : ℕ) : ℝ) with hjR_def
  let Dset : Fin (m + 3) → Finset (ZMod N) := fun i => A.filter fun a => (N : ℝ) / jR ≤ cnt i a
  refine ⟨Finset.univ.biUnion Dset, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 ha
    exact (Finset.mem_filter.1 hi).1
  · have h1 : ((Finset.univ.biUnion Dset).card : ℝ) ≤ ∑ i, ((Dset i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∀ i, (N : ℝ) / jR * (Dset i).card ≤ ∑ a ∈ A, (cnt i a : ℝ) := by
      intro i
      calc (N : ℝ) / jR * (Dset i).card = ∑ _a ∈ Dset i, (N : ℝ) / jR := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ Dset i, (cnt i a : ℝ) :=
            Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2
        _ ≤ ∑ a ∈ A, (cnt i a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
    have h3 : (N : ℝ) / jR * ∑ i, ((Dset i).card : ℝ) ≤ η / jR * (N : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ i, (N : ℝ) / jR * (Dset i).card ≤ ∑ i, ∑ a ∈ A, (cnt i a : ℝ) :=
            Finset.sum_le_sum fun i _ => h2 i
        _ ≤ E.card := by exact_mod_cast hsumE
        _ ≤ η / jR * (N : ℝ) ^ 2 := hEcard
    have h4' : ∑ i, ((Dset i).card : ℝ) ≤ η * N := by
      have e1 : (N : ℝ) / jR * ∑ i, ((Dset i).card : ℝ) =
          ((N : ℝ) / jR) * (∑ i, ((Dset i).card : ℝ)) := rfl
      have e2 : η / jR * (N : ℝ) ^ 2 = ((N : ℝ) / jR) * (η * N) := by ring
      rw [e2] at h3
      exact le_of_mul_le_mul_left h3 (by positivity)
    linarith
  · by_contra hne
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    obtain ⟨ha1, hsum⟩ := Finset.mem_filter.1 ha
    have haA : ∀ i, a i ∈ A ∧ a i ∉ Finset.univ.biUnion Dset := fun i =>
      Finset.mem_sdiff.1 (Fintype.mem_piFinset.1 ha1 i)
    obtain ⟨z, hz⟩ := exists_potential m b a hsum
    -- every translate is a canonical cycle, hence meets `E`
    have hcycle : ∀ t : ZMod N, (fun i => (i, t + z i)) ∈ canonCycles (cycGraph m A b) (cpart N m) := by
      intro t
      rw [mem_canonCycles]
      refine ⟨fun i => by simp [cpart], fun i => ?_⟩
      rw [rot_eq]
      simp only [cycGraph, SimpleGraph.fromRel_adj, cycRel]
      refine ⟨fun h => fin_add_one_ne m i (congrArg Prod.fst h).symm, Or.inl ⟨by first | rfl | trivial, ?_⟩⟩
      have : t + z (i + 1) - (t + z i) + wrapC m b i = a i := by rw [← hz i]; ring
      rw [this]; exact (haA i).1
    have hedge : ∀ t : ZMod N, ∀ i, s(((i, t + z i) : Fin (m + 3) × ZMod N),
        (finRotate (m + 3) i, t + z (finRotate (m + 3) i))) = cedge m b i (a i) (t + z i) := by
      intro t i
      rw [rot_eq]
      unfold cedge
      have : t + z (i + 1) = t + z i + a i - wrapC m b i := by rw [← hz i]; ring
      rw [this]
    let T : Fin (m + 3) → Finset (ZMod N) := fun i =>
      Finset.univ.filter fun t => cedge m b i (a i) (t + z i) ∈ E
    have hcover : (N : ℝ) ≤ ∑ i, ((T i).card : ℝ) := by
      have hsub : (Finset.univ : Finset (ZMod N)) ⊆ Finset.univ.biUnion T := by
        intro t _
        obtain ⟨i, hi⟩ := hE _ (hcycle t)
        rw [hedge] at hi
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      rw [Finset.card_univ, ZMod.card] at this
      exact_mod_cast this
    have hT : ∀ i, (T i).card ≤ cnt i (a i) := by
      intro i
      apply Finset.card_le_card_of_injOn (fun t => cedge m b i (a i) (t + z i))
      · intro t ht
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).2,
          Finset.mem_image.2 ⟨t + z i, Finset.mem_univ _, rfl⟩⟩
      · intro t _ t' _ h
        exact add_right_cancel (cedge_inj h).2.2
    have hsmall : ∀ i, (cnt i (a i) : ℝ) < (N : ℝ) / jR := by
      intro i
      by_contra hc
      push Not at hc
      exact (haA i).2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_filter.2 ⟨(haA i).1, hc⟩⟩)
    have hlt : ∑ i, ((T i).card : ℝ) < N := by
      calc ∑ i, ((T i).card : ℝ) ≤ ∑ i, (cnt i (a i) : ℝ) :=
            Finset.sum_le_sum fun i _ => by exact_mod_cast hT i
        _ < ∑ _i : Fin (m + 3), (N : ℝ) / jR :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hsmall i
        _ = N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hjR_def]
            field_simp
    linarith

/-- Characters `χ_r(x) = e(r x / N)` of `ZMod N`. -/
def chi (N : ℕ) [NeZero N] (r x : ZMod N) : ℂ := ZMod.stdAddChar (r * x)

/-- Normalised Fourier coefficient of `1_A`. -/
def fhat (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (r : ZMod N) : ℂ :=
  (1 / (N : ℂ)) * ∑ x ∈ A, (starRingEnd ℂ) (chi N r x)

/-- Normalised `j`-fold convolution `C_j(x) = #{a ∈ A^j : Σ a = x} / N^(j-1)`. -/
def convC (N j : ℕ) [NeZero N] (A : Finset (ZMod N)) (x : ZMod N) : ℝ :=
  (solCount N j A x : ℝ) / (N : ℝ) ^ (j - 1)

theorem chi_norm (N : ℕ) [NeZero N] (r x : ZMod N) : ‖chi N r x‖ = 1 := by
  simp [chi, ZMod.stdAddChar_apply]

theorem chi_add (N : ℕ) [NeZero N] (r x y : ZMod N) :
    chi N r (x + y) = chi N r x * chi N r y := by
  unfold chi
  rw [mul_add, AddChar.map_add_eq_mul]

theorem chi_nsmul (N : ℕ) [NeZero N] (r x : ZMod N) (k : ℕ) :
    chi N r (k • x) = chi N r x ^ k := by
  unfold chi
  rw [mul_smul_comm, AddChar.map_nsmul_eq_pow]

theorem chi_shift (N : ℕ) [NeZero N] (r x y : ZMod N) :
    ‖chi N r (x - y) - chi N r x‖ = ‖chi N r y - 1‖ := by
  have h : chi N r x = chi N r (x - y) * chi N r y := by
    rw [← chi_add, sub_add_cancel]
  rw [h, show chi N r (x - y) - chi N r (x - y) * chi N r y =
      chi N r (x - y) * (1 - chi N r y) by ring, norm_mul, chi_norm, one_mul, norm_sub_rev]

theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ k * ‖z - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖z ^ (k + 1) - 1‖ = ‖z * (z ^ k - 1) + (z - 1)‖ := by congr 1; ring
      _ ≤ ‖z * (z ^ k - 1)‖ + ‖z - 1‖ := norm_add_le _ _
      _ = ‖z ^ k - 1‖ + ‖z - 1‖ := by rw [norm_mul, hz, one_mul]
      _ ≤ k * ‖z - 1‖ + ‖z - 1‖ := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; ring

theorem chi_zero (N : ℕ) [NeZero N] (r : ZMod N) : chi N r 0 = 1 := by
  simp [chi]

theorem chi_conj (N : ℕ) [NeZero N] (r x : ZMod N) :
    (starRingEnd ℂ) (chi N r x) = chi N r (-x) := by
  have h1 : chi N r (-x) * chi N r x = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]
  have h2 : (starRingEnd ℂ) (chi N r x) * chi N r x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, chi_norm]; norm_num
  have hne : chi N r x ≠ 0 := by
    intro h; have := chi_norm N r x; rw [h, norm_zero] at this; norm_num at this
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

theorem chi_orth (N : ℕ) [NeZero N] (z : ZMod N) :
    ∑ r, chi N r z = if z = 0 then (N : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := N)) z (ZMod.isPrimitive_stdAddChar N)
  simpa [chi, ZMod.card] using this

theorem chi_sum (N : ℕ) [NeZero N] (r : ZMod N) {ι : Type*} (s : Finset ι) (t : ι → ZMod N) :
    chi N r (∑ i ∈ s, t i) = ∏ i ∈ s, chi N r (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

/-- Lemma 6 (E/M): normalised Fourier identities. -/
theorem lemma6_fourier (N : ℕ) [NeZero N] (A : Finset (ZMod N)) :
    (∀ r, ‖fhat N A r‖ ≤ 1) ∧ ∑ r, ‖fhat N A r‖ ^ 2 = (A.card : ℝ) / N ∧
      ∀ j, 1 ≤ j → ∀ x, ((convC N j A x : ℝ) : ℂ) = ∑ r, fhat N A r ^ j * chi N r x := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hNR : (0 : ℝ) < N := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    positivity
  have hAN : A.card ≤ N := by simpa [ZMod.card] using Finset.card_le_univ A
  have hf : ∀ r, fhat N A r = (1 / (N : ℂ)) * ∑ x ∈ A, chi N r (-x) := by
    intro r; simp only [fhat, chi_conj]
  have hfc : ∀ r, (starRingEnd ℂ) (fhat N A r) = (1 / (N : ℂ)) * ∑ y ∈ A, chi N r y := by
    intro r; simp [fhat, map_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [hf, norm_mul]
    have h1 : ‖∑ x ∈ A, chi N r (-x)‖ ≤ A.card := by
      calc ‖∑ x ∈ A, chi N r (-x)‖ ≤ ∑ x ∈ A, ‖chi N r (-x)‖ := norm_sum_le _ _
        _ = A.card := by simp [chi_norm]
    have h2 : ‖(1 / (N : ℂ))‖ = 1 / (N : ℝ) := by simp
    rw [h2]
    calc 1 / (N : ℝ) * ‖∑ x ∈ A, chi N r (-x)‖ ≤ 1 / (N : ℝ) * A.card :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one hNR]; exact_mod_cast hAN
  · apply Complex.ofReal_injective
    have hC : ((∑ r, ‖fhat N A r‖ ^ 2 : ℝ) : ℂ) =
        ∑ r, fhat N A r * (starRingEnd ℂ) (fhat N A r) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hC, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    simp_rw [hfc, hf]
    calc ∑ r, (1 / (N : ℂ)) * (∑ x ∈ A, chi N r (-x)) * ((1 / (N : ℂ)) * ∑ y ∈ A, chi N r y)
        = (1 / (N : ℂ)) ^ 2 * ∑ x ∈ A, ∑ y ∈ A, ∑ r, chi N r (-y + x) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_mul, chi_add]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ = (1 / (N : ℂ)) ^ 2 * ∑ x ∈ A, (N : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          simp_rw [chi_orth, neg_add_eq_zero]
          simp [hx]
      _ = (A.card : ℂ) / N := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  · intro j hj x
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hpow : ∀ r, fhat N A r ^ (i + 1) = (1 / (N : ℂ)) ^ (i + 1) *
        ∑ t ∈ Fintype.piFinset (fun _ : Fin (i + 1) => A), chi N r (-(∑ k, t k)) := by
      intro r
      rw [hf, mul_pow]
      congr 1
      rw [← Fin.prod_const, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_neg_distrib, chi_sum]
    simp_rw [hpow]
    have hstep : ∑ r, (1 / (N : ℂ)) ^ (i + 1) *
        (∑ t ∈ Fintype.piFinset (fun _ : Fin (i + 1) => A), chi N r (-(∑ k, t k))) * chi N r x
        = (1 / (N : ℂ)) ^ (i + 1) * ∑ t ∈ Fintype.piFinset (fun _ : Fin (i + 1) => A),
            ∑ r, chi N r (-(∑ k, t k) + x) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul, chi_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hstep]
    simp_rw [chi_orth, neg_add_eq_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    unfold convC solCount
    push_cast
    have key : ((1 : ℂ) / N) ^ (i + 1) * (N : ℂ) ^ (i + 1) = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ hN, one_pow]
    have fin : ∀ c : ℂ, c / (N : ℂ) ^ i = (1 / (N : ℂ)) ^ (i + 1) * (c * N) := by
      intro c
      rw [div_eq_iff (pow_ne_zero _ hN)]
      linear_combination (-c) * key
    exact fin _

/-- Lemma 7 (E): bounded simultaneous almost-period for at most `R` characters. -/
theorem lemma7_almost_period (R : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ (N : ℕ) [NeZero N] (S : Finset (ZMod N)), S.card ≤ R →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ Q ∧ ∀ r ∈ S, ‖chi N r (m : ZMod N) - 1‖ ≤ ξ := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / ξ)
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  have hK0 : 0 < K := by exact_mod_cast hKpos
  have hξK : 2 / (K : ℝ) ≤ ξ := by
    rw [div_le_iff₀ hKpos]; rw [div_le_iff₀ hξ] at hK; linarith
  refine ⟨(2 * K + 1) ^ (2 * R), Nat.one_le_pow _ _ (by omega), fun N _ S hS => ?_⟩
  have hnn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ (K : ℝ) * (z.re + 1) ∧ 0 ≤ (K : ℝ) * (z.im + 1) := by
    intro z hz
    have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
    have him := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
    constructor <;> apply mul_nonneg hKpos.le <;> linarith
  have hcoord : ∀ z : ℂ, ‖z‖ = 1 →
      ⌊(K : ℝ) * (z.re + 1)⌋₊ < 2 * K + 1 ∧ ⌊(K : ℝ) * (z.im + 1)⌋₊ < 2 * K + 1 := by
    intro z hz
    have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
    have him := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
    constructor
    · rw [Nat.floor_lt (hnn z hz).1]; push_cast; nlinarith
    · rw [Nat.floor_lt (hnn z hz).2]; push_cast; nlinarith
  let rec_ : Fin ((2 * K + 1) ^ (2 * R) + 1) → (S → Fin (2 * K + 1) × Fin (2 * K + 1)) :=
    fun u r => (⟨_, (hcoord _ (chi_norm N r.1 (u.1 : ZMod N))).1⟩,
      ⟨_, (hcoord _ (chi_norm N r.1 (u.1 : ZMod N))).2⟩)
  have hcard : Fintype.card (S → Fin (2 * K + 1) × Fin (2 * K + 1)) <
      Fintype.card (Fin ((2 * K + 1) ^ (2 * R) + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    calc ((2 * K + 1) * (2 * K + 1)) ^ S.card ≤ ((2 * K + 1) * (2 * K + 1)) ^ R :=
          Nat.pow_le_pow_right (by positivity) hS
      _ = (2 * K + 1) ^ (2 * R) := by rw [pow_mul, sq]
      _ < _ := Nat.lt_succ_self _
  have fl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ⌊x⌋₊ = ⌊y⌋₊ → |x - y| < 1 := by
    intro x y hx hy h
    have h1 := Nat.lt_floor_add_one x
    have h2 := Nat.lt_floor_add_one y
    have h3 := Nat.floor_le hx
    have h4 := Nat.floor_le hy
    rw [h] at h1 h3
    rw [abs_lt]; constructor <;> linarith
  have key : ∀ u v : Fin ((2 * K + 1) ^ (2 * R) + 1), u.1 < v.1 → rec_ u = rec_ v →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ (2 * K + 1) ^ (2 * R) ∧
        ∀ r ∈ S, ‖chi N r (m : ZMod N) - 1‖ ≤ ξ := by
    intro u v hlt he
    refine ⟨v.1 - u.1, by omega, by have := v.2; omega, fun r hr => ?_⟩
    have h1 := congrFun he ⟨r, hr⟩
    simp only [rec_, Prod.mk.injEq, Fin.mk.injEq] at h1
    obtain ⟨hre, him⟩ := h1
    set a := chi N r (u.1 : ZMod N) with ha
    set b := chi N r (v.1 : ZMod N) with hb
    have hab : b = a * chi N r ((v.1 - u.1 : ℕ) : ZMod N) := by
      rw [ha, hb, ← chi_add, ← Nat.cast_add]
      congr 2
      omega
    have hnorm : ‖chi N r ((v.1 - u.1 : ℕ) : ZMod N) - 1‖ = ‖b - a‖ := by
      rw [hab, show a * chi N r ((v.1 - u.1 : ℕ) : ZMod N) - a =
        a * (chi N r ((v.1 - u.1 : ℕ) : ZMod N) - 1) by ring, norm_mul, ha, chi_norm, one_mul]
    rw [hnorm]
    have hna : ‖a‖ = 1 := chi_norm _ _ _
    have hnb : ‖b‖ = 1 := chi_norm _ _ _
    have e1 := fl _ _ (hnn a hna).1 (hnn b hnb).1 hre
    have e2 := fl _ _ (hnn a hna).2 (hnn b hnb).2 him
    rw [show (K : ℝ) * (a.re + 1) - K * (b.re + 1) = K * (a.re - b.re) by ring, abs_mul,
      abs_of_pos hKpos] at e1
    rw [show (K : ℝ) * (a.im + 1) - K * (b.im + 1) = K * (a.im - b.im) by ring, abs_mul,
      abs_of_pos hKpos] at e2
    have e3 : ‖b - a‖ ≤ |a.re - b.re| + |a.im - b.im| := by
      calc ‖b - a‖ ≤ |(b - a).re| + |(b - a).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |a.re - b.re| + |a.im - b.im| := by
          rw [Complex.sub_re, Complex.sub_im, abs_sub_comm b.re, abs_sub_comm b.im]
    have e4 : (K : ℝ) * (|a.re - b.re| + |a.im - b.im|) < 2 := by linarith
    have e5 : |a.re - b.re| + |a.im - b.im| < 2 / K := by
      rw [lt_div_iff₀ hKpos]; linarith
    linarith
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt rec_ hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
  · exact key u v h heq
  · exact key v u h heq.symm

/-- Lemma 8 (E from 6,7): common almost-period for all convolution orders `3 ≤ j ≤ J`. -/
theorem lemma8_common_period {J : ℕ} (hJ : 3 ≤ J) {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)),
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ Q ∧ ∀ x : ZMod N, ∀ j, 3 ≤ j → j ≤ J → ∀ k ≤ J,
        |convC N j A (x - ((k * m : ℕ) : ZMod N)) - convC N j A x| ≤ δ := by
  set ρ : ℝ := δ / 4 with hρ
  set ξ : ℝ := δ / (2 * J) with hξ_def
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hξ : 0 < ξ := by positivity
  obtain ⟨Q, hQ1, hQ⟩ := lemma7_almost_period ⌈16 / δ ^ 2⌉₊ hξ
  refine ⟨Q, hQ1, fun N _ A => ?_⟩
  obtain ⟨hb1, hpars, hconv⟩ := lemma6_fourier N A
  have hNpos : (0 : ℝ) < N := by
    have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    positivity
  have hAN : (A.card : ℝ) / N ≤ 1 := by
    have : A.card ≤ N := by simpa [ZMod.card] using Finset.card_le_univ A
    rw [div_le_one hNpos]; exact_mod_cast this
  set S := Finset.univ.filter fun r : ZMod N => ρ ≤ ‖fhat N A r‖ with hS_def
  have hS : S.card ≤ ⌈16 / δ ^ 2⌉₊ := by
    have h1 : (S.card : ℝ) * ρ ^ 2 ≤ 1 := by
      calc (S.card : ℝ) * ρ ^ 2 = ∑ _r ∈ S, ρ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ S, ‖fhat N A r‖ ^ 2 := Finset.sum_le_sum fun r hr =>
            pow_le_pow_left₀ (by positivity) (Finset.mem_filter.1 hr).2 2
        _ ≤ ∑ r, ‖fhat N A r‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun _ _ _ => by positivity)
        _ ≤ 1 := hpars ▸ hAN
    have h2 : (S.card : ℝ) ≤ 16 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : ρ ^ 2 = δ ^ 2 / 16 := by rw [hρ]; ring
      nlinarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  obtain ⟨m, hm1, hmQ, hm⟩ := hQ N S hS
  refine ⟨m, hm1, hmQ, fun x j hj3 hjJ k hk => ?_⟩
  set y : ZMod N := ((k * m : ℕ) : ZMod N) with hy_def
  have hy : y = k • (m : ZMod N) := by rw [hy_def, nsmul_eq_mul]; push_cast; ring
  have hterm : ∀ r, ‖fhat N A r ^ j * (chi N r (x - y) - chi N r x)‖ ≤
      δ / 2 * ‖fhat N A r‖ ^ 2 := by
    intro r
    rw [norm_mul, norm_pow, chi_shift]
    set t := ‖fhat N A r‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have ht1 : t ≤ 1 := hb1 r
    have hc2 : ‖chi N r y - 1‖ ≤ 2 := by
      calc ‖chi N r y - 1‖ ≤ ‖chi N r y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [chi_norm, norm_one]; norm_num
    have hc0 : 0 ≤ ‖chi N r y - 1‖ := norm_nonneg _
    have htj : t ^ j ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 (by omega)
    by_cases hr : ρ ≤ t
    · have hrS : r ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩
      have hc : ‖chi N r y - 1‖ ≤ δ / 2 := by
        rw [hy, chi_nsmul]
        calc ‖chi N r (m : ZMod N) ^ k - 1‖ ≤ k * ‖chi N r (m : ZMod N) - 1‖ :=
              norm_pow_sub_one_le (chi_norm _ _ _) k
          _ ≤ J * ξ := mul_le_mul (by exact_mod_cast hk) (hm r hrS) (norm_nonneg _) hJpos.le
          _ = δ / 2 := by rw [hξ_def]; field_simp
      calc t ^ j * ‖chi N r y - 1‖ ≤ t ^ 2 * (δ / 2) := mul_le_mul htj hc hc0 (by positivity)
        _ = δ / 2 * t ^ 2 := by ring
    · push Not at hr
      have htj3 : t ^ j ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 hj3
      have h3 : t ^ 3 ≤ ρ * t ^ 2 := by
        have : t ^ 3 = t * t ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hr.le (by positivity)
      calc t ^ j * ‖chi N r y - 1‖ ≤ (ρ * t ^ 2) * 2 :=
            mul_le_mul (htj3.trans h3) hc2 hc0 (by positivity)
        _ = δ / 2 * t ^ 2 := by rw [hρ]; ring
  have hj1 : 1 ≤ j := by omega
  have heq : (((convC N j A (x - y) - convC N j A x : ℝ)) : ℂ) =
      ∑ r, fhat N A r ^ j * (chi N r (x - y) - chi N r x) := by
    rw [Complex.ofReal_sub, hconv j hj1, hconv j hj1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have habs : |convC N j A (x - y) - convC N j A x| =
      ‖(((convC N j A (x - y) - convC N j A x : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, heq]
  calc ‖∑ r, fhat N A r ^ j * (chi N r (x - y) - chi N r x)‖
      ≤ ∑ r, ‖fhat N A r ^ j * (chi N r (x - y) - chi N r x)‖ := norm_sum_le _ _
    _ ≤ ∑ r, δ / 2 * ‖fhat N A r‖ ^ 2 := Finset.sum_le_sum fun r _ => hterm r
    _ = δ / 2 * ((A.card : ℝ) / N) := by rw [← Finset.mul_sum, hpars]
    _ ≤ δ / 2 * 1 := mul_le_mul_of_nonneg_left hAN (by positivity)
    _ ≤ δ := by linarith

/-- Lemma 9 statement (deletion interface): simultaneous deletion of the shifted sums.
`Q` depends only on `(J, η)`, not on `n` or `A`. Words are lists (ordered tuples).
This is the ONLY deletion-side statement consumed by the assembly (Lemma 14). -/
def Lemma9Statement : Prop :=
  ∀ J : ℕ, 3 ≤ J → ∀ η : ℝ, 0 < η →
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ 2 * a ≤ n) →
      (∀ w : List ℕ, (∀ a ∈ w, a ∈ A) → 3 ≤ w.length → w.length ≤ J → w.sum ≠ n) →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ Q ∧ ∃ B ⊆ A,
        (A.card : ℝ) ≤ B.card + ((J : ℝ) + 1) ^ 2 * η * ((J : ℝ) + 1) * n ∧
        ∀ w : List ℕ, (∀ a ∈ w, a ∈ B) → 3 ≤ w.length → w.length ≤ J →
          ∀ k ≤ w.length, w.sum + k * m ≠ n

theorem natCast_inj_of_lt {N u v : ℕ} (hu : u < N) (hv : v < N)
    (h : (u : ZMod N) = (v : ZMod N)) : u = v := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h
  exact h

/-- Lemma 9 (E), proved from Lemmas 5 and 8: embed into `ZMod ((J+1) n)`. -/
theorem lemma9_shifted_deletion : Lemma9Statement := by
  intro J hJ η hη
  classical
  have h5 : ∀ j ∈ Finset.Icc 3 J, ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N] (b : ZMod N)
      (A : Finset (ZMod N)), (solCount N j A b : ℝ) ≤ δ * (N : ℝ) ^ (j - 1) →
      ∃ D ⊆ A, (D.card : ℝ) ≤ η * N ∧ solCount N j (A \ D) b = 0 :=
    fun j hj => lemma5_arith_removal (Finset.mem_Icc.1 hj).1 hη
  choose! δf hδpos hδf using h5
  have hne : (Finset.Icc 3 J).Nonempty := ⟨3, Finset.mem_Icc.2 ⟨le_rfl, hJ⟩⟩
  set δ : ℝ := min 1 ((Finset.Icc 3 J).inf' hne δf) with hδ_def
  have hδ : 0 < δ := lt_min one_pos ((Finset.lt_inf'_iff hne).2 fun j hj => hδpos j hj)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδj : ∀ j ∈ Finset.Icc 3 J, δ ≤ δf j :=
    fun j hj => (min_le_right _ _).trans (Finset.inf'_le _ hj)
  obtain ⟨Q, hQ1, hQ⟩ := lemma8_common_period hJ hδ hδ1
  refine ⟨Q, hQ1, fun n hn A hA hfree => ?_⟩
  set N : ℕ := (J + 1) * n with hN
  have hNpos : 0 < N := Nat.mul_pos (by omega) hn
  have : NeZero N := ⟨hNpos.ne'⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hAlt : ∀ a ∈ A, a < N := by
    intro a ha
    have := (hA a ha).2
    have : n ≤ J * n := Nat.le_mul_of_pos_left n (by omega)
    rw [hN]; nlinarith
  set A' : Finset (ZMod N) := A.image (fun a : ℕ => (a : ZMod N)) with hA'
  obtain ⟨m, hm1, hmQ, hm⟩ := hQ N A'
  -- C_j(n) = 0
  have hzero : ∀ j, 3 ≤ j → j ≤ J → solCount N j A' (n : ZMod N) = 0 := by
    intro j hj3 hjJ
    apply Finset.card_eq_zero.2
    apply Finset.filter_eq_empty_iff.2
    intro a ha hsum
    have ha' := Fintype.mem_piFinset.1 ha
    have hex : ∀ i, ∃ b, b ∈ A ∧ (b : ZMod N) = a i := fun i => Finset.mem_image.1 (ha' i)
    choose b hbA hb using hex
    have hsumb : ((∑ i, b i : ℕ) : ZMod N) = (n : ZMod N) := by
      rw [Nat.cast_sum, ← hsum]
      exact Finset.sum_congr rfl fun i _ => hb i
    have hb2 : 2 * (∑ i, b i) ≤ j * n := by
      rw [Finset.mul_sum]
      calc ∑ i, 2 * b i ≤ ∑ _i : Fin j, n := Finset.sum_le_sum fun i _ => (hA _ (hbA i)).2
        _ = j * n := by simp
    have hlt : (∑ i, b i) < N := by
      have : j * n ≤ J * n := Nat.mul_le_mul_right _ hjJ
      rw [hN]; nlinarith
    have hnN : n < N := by rw [hN]; nlinarith
    have heq := natCast_inj_of_lt hlt hnN hsumb
    apply hfree (List.ofFn b)
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact hbA i
    · simpa using hj3
    · simpa using hjJ
    · rw [List.sum_ofFn]; exact heq
  -- few shifted solutions
  have hfew : ∀ p ∈ Finset.Icc 3 J ×ˢ Finset.range (J + 1),
      (solCount N p.1 A' ((n : ZMod N) - ((p.2 * m : ℕ) : ZMod N)) : ℝ) ≤
        δf p.1 * (N : ℝ) ^ (p.1 - 1) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨hj3, hjJ⟩ := Finset.mem_Icc.1 hp1
    have hk : p.2 ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp2)
    have h := hm (n : ZMod N) p.1 hj3 hjJ p.2 hk
    have h0 : convC N p.1 A' (n : ZMod N) = 0 := by
      simp [convC, hzero p.1 hj3 hjJ]
    rw [h0, sub_zero] at h
    have h1 : convC N p.1 A' ((n : ZMod N) - ((p.2 * m : ℕ) : ZMod N)) ≤ δ := (abs_le.1 h).2
    have hpow : (0 : ℝ) < (N : ℝ) ^ (p.1 - 1) := by positivity
    unfold convC at h1
    rw [div_le_iff₀ hpow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hδj p.1 hp1) hpow.le)
  have hdel : ∀ p ∈ Finset.Icc 3 J ×ˢ Finset.range (J + 1), ∃ D ⊆ A', (D.card : ℝ) ≤ η * N ∧
      solCount N p.1 (A' \ D) ((n : ZMod N) - ((p.2 * m : ℕ) : ZMod N)) = 0 := by
    intro p hp
    exact hδf p.1 (Finset.mem_product.1 hp).1 N _ A' (hfew p hp)
  choose! Df hDsub hDcard hDzero using hdel
  set S := Finset.Icc 3 J ×ˢ Finset.range (J + 1) with hS
  set Dt := S.biUnion Df with hDt
  have hScard : (S.card : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := by
    have : S.card ≤ (J + 1) ^ 2 := by
      rw [hS, Finset.card_product, Nat.card_Icc, Finset.card_range, sq]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast this
  have hDtcard : (Dt.card : ℝ) ≤ ((J : ℝ) + 1) ^ 2 * η * ((J : ℝ) + 1) * n := by
    have h1 : (Dt.card : ℝ) ≤ ∑ p ∈ S, ((Df p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ p ∈ S, ((Df p).card : ℝ) ≤ ∑ _p ∈ S, η * N := Finset.sum_le_sum hDcard
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hNR' : (N : ℝ) = ((J : ℝ) + 1) * n := by rw [hN]; push_cast; ring
    rw [hNR'] at h2
    have : (S.card : ℝ) * (η * (((J : ℝ) + 1) * n)) ≤
        ((J : ℝ) + 1) ^ 2 * (η * (((J : ℝ) + 1) * n)) :=
      mul_le_mul_of_nonneg_right hScard (by positivity)
    nlinarith
  refine ⟨m, hm1, hmQ, A.filter (fun a : ℕ => ((a : ℕ) : ZMod N) ∉ Dt), Finset.filter_subset _ _, ?_, ?_⟩
  · have hsplit := Finset.card_filter_add_card_filter_not (s := A)
      (fun a : ℕ => ((a : ℕ) : ZMod N) ∉ Dt)
    have hbad : (A.filter fun a : ℕ => ¬ ((a : ℕ) : ZMod N) ∉ Dt).card ≤ Dt.card := by
      apply Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod N))
      · intro a ha
        have := (Finset.mem_filter.1 ha).2
        push Not at this
        exact this
      · intro a ha b hb hab
        exact natCast_inj_of_lt (hAlt a (Finset.mem_filter.1 ha).1)
          (hAlt b (Finset.mem_filter.1 hb).1) hab
    have h3 : (A.card : ℝ) = (A.filter fun a : ℕ => ((a : ℕ) : ZMod N) ∉ Dt).card +
        (A.filter fun a : ℕ => ¬ ((a : ℕ) : ZMod N) ∉ Dt).card := by
      rw [← hsplit, Nat.cast_add]
    have h4 : ((A.filter fun a : ℕ => ¬ ((a : ℕ) : ZMod N) ∉ Dt).card : ℝ) ≤ Dt.card := by
      exact_mod_cast hbad
    linarith
  · intro w hw h3 hJw k hk hsum
    have hp : (w.length, k) ∈ S :=
      Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h3, hJw⟩, Finset.mem_range.2 (by omega)⟩
    have hz := hDzero (w.length, k) hp
    have hne0 : solCount N w.length (A' \ Df (w.length, k))
        ((n : ZMod N) - ((k * m : ℕ) : ZMod N)) ≠ 0 := by
      apply Finset.card_ne_zero.2
      refine ⟨fun i => ((w.get i : ℕ) : ZMod N), Finset.mem_filter.2 ⟨?_, ?_⟩⟩
      · apply Fintype.mem_piFinset.2
        intro i
        have hwi : w.get i ∈ w := List.get_mem w i
        have hB := hw _ hwi
        obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hB
        refine Finset.mem_sdiff.2 ⟨Finset.mem_image.2 ⟨_, hA1, rfl⟩, fun hD => hA2 ?_⟩
        exact Finset.mem_biUnion.2 ⟨_, hp, hD⟩
      · have hs : ∑ i, w.get i = w.sum := by
          rw [← List.sum_ofFn, List.ofFn_get]
        rw [← Nat.cast_sum, hs, eq_sub_iff_add_eq, ← Nat.cast_add, hsum]
    exact hne0 hz

/-! ## Model side: Lemmas 10–13 (sorry-free) -/

/-- `(sum, length)` of finite words with letters in `B`. -/
def achievable (B : Finset ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ w : List ℕ, (∀ a ∈ w, a ∈ B) ∧ w.sum = p.1 ∧ w.length = p.2}

/-- The closed interval `[s/n, (s + ℓ m)/n]` attached to `p = (s, ℓ)`. -/
def piece (n m : ℕ) (p : ℕ × ℕ) : Set ℝ :=
  Icc ((p.1 : ℝ) / n) (((p.1 : ℝ) + (p.2 : ℝ) * m) / n)

/-- The interval-generated model on `ZMod (q+1)` (blueprint (10.1), `m = q+1`). -/
def model (n q : ℕ) (B : Finset ℕ) (g : ZMod (q + 1)) : Set ℝ :=
  ⋃ p : {p : ℕ × ℕ // p ∈ achievable B ∧ ((p.1 : ℕ) : ZMod (q + 1)) = g},
    piece n (q + 1) p.1

theorem mem_model {n q : ℕ} {B : Finset ℕ} {g : ZMod (q + 1)} {x : ℝ} :
    x ∈ model n q B g ↔
      ∃ p ∈ achievable B, ((p.1 : ℕ) : ZMod (q + 1)) = g ∧ x ∈ piece n (q + 1) p := by
  simp only [model, mem_iUnion]
  constructor
  · rintro ⟨⟨p, hp, hg⟩, hx⟩
    exact ⟨p, hp, hg, hx⟩
  · rintro ⟨p, hp, hg, hx⟩
    exact ⟨⟨p, hp, hg⟩, hx⟩

theorem achievable_zero (B : Finset ℕ) : ((0, 0) : ℕ × ℕ) ∈ achievable B :=
  ⟨[], by simp, rfl, rfl⟩

theorem achievable_add {B : Finset ℕ} {p p' : ℕ × ℕ} (hp : p ∈ achievable B)
    (hp' : p' ∈ achievable B) : p + p' ∈ achievable B := by
  obtain ⟨w, hw, hs, hl⟩ := hp
  obtain ⟨w', hw', hs', hl'⟩ := hp'
  refine ⟨w ++ w', ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hw a h
    · exact hw' a h
  · simp [List.sum_append, hs, hs']
  · simp [List.length_append, hl, hl']

theorem length_le_sum {w : List ℕ} (hw : ∀ a ∈ w, 1 ≤ a) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem achievable_snd_le {B : Finset ℕ} (hB : ∀ a ∈ B, 1 ≤ a) {p : ℕ × ℕ}
    (hp : p ∈ achievable B) : p.2 ≤ p.1 := by
  obtain ⟨w, hw, hs, hl⟩ := hp
  rw [← hs, ← hl]
  exact length_le_sum fun a ha => hB a (hw a ha)

theorem piece_add {n m : ℕ} {p p' : ℕ × ℕ} {s t : ℝ} (hs : s ∈ piece n m p)
    (ht : t ∈ piece n m p') : s + t ∈ piece n m (p + p') := by
  simp only [piece, mem_Icc, Prod.fst_add, Prod.snd_add, Nat.cast_add] at *
  constructor
  · calc ((p.1 : ℝ) + p'.1) / n = (p.1 : ℝ) / n + (p'.1 : ℝ) / n := add_div _ _ _
      _ ≤ s + t := add_le_add hs.1 ht.1
  · calc s + t ≤ ((p.1 : ℝ) + p.2 * m) / n + ((p'.1 : ℝ) + p'.2 * m) / n :=
          add_le_add hs.2 ht.2
      _ = _ := by ring

/-- Lemma 10.1: nonnegativity. -/
theorem model_nonneg (n q : ℕ) (B : Finset ℕ) (g : ZMod (q + 1)) (t : ℝ)
    (ht : t ∈ model n q B g) : 0 ≤ t := by
  obtain ⟨p, -, -, ht⟩ := mem_model.1 ht
  exact le_trans (by positivity) ht.1

/-- Lemma 10.3: origin. -/
theorem model_origin (n q : ℕ) (B : Finset ℕ) : (0 : ℝ) ∈ model n q B 0 :=
  mem_model.2 ⟨(0, 0), achievable_zero B, by simp, by simp [piece]⟩

/-- Lemma 10.4: additivity. -/
theorem model_additive (n q : ℕ) (B : Finset ℕ) (g h : ZMod (q + 1)) (s t : ℝ)
    (hs : s ∈ model n q B g) (ht : t ∈ model n q B h) : s + t ∈ model n q B (g + h) := by
  obtain ⟨p, hp, hpg, hs⟩ := mem_model.1 hs
  obtain ⟨p', hp', hpg', ht⟩ := mem_model.1 ht
  refine mem_model.2 ⟨p + p', achievable_add hp hp', ?_, piece_add hs ht⟩
  simp [Nat.cast_add, hpg, hpg']

/-- Lemma 10.2: closedness (the union is locally finite since `ℓ ≤ s` and `s < (x+1) n`). -/
theorem model_closed {n : ℕ} (hn : 0 < n) (q : ℕ) {B : Finset ℕ} (hB : ∀ a ∈ B, 1 ≤ a)
    (g : ZMod (q + 1)) : IsClosed (model n q B g) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply LocallyFinite.isClosed_iUnion
  · intro x
    refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), ?_⟩
    set K : ℕ := ⌈(x + 1) * n⌉₊
    refine ((Finset.range K ×ˢ Finset.range K : Finset (ℕ × ℕ)).finite_toSet.preimage
      Subtype.val_injective.injOn).subset ?_
    intro i hi
    obtain ⟨y, hy⟩ := hi
    set p : ℕ × ℕ := i.1
    have hp : p ∈ achievable B := i.2.1
    have hy1 : y ∈ piece n (q + 1) p := hy.1
    have hy2' : y < x + 1 := hy.2
    have h1 : (p.1 : ℝ) ≤ y * n := (div_le_iff₀ hnR).1 hy1.1
    have h2 : (p.1 : ℝ) < K := by
      calc (p.1 : ℝ) ≤ y * n := h1
        _ < (x + 1) * n := mul_lt_mul_of_pos_right hy2' hnR
        _ ≤ K := Nat.le_ceil _
    have h3 : p.1 < K := by exact_mod_cast h2
    have h4 := achievable_snd_le hB hp
    show p ∈ ((Finset.range K ×ˢ Finset.range K : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨h3, by omega⟩
  · intro _
    exact isClosed_Icc

/-- Upper cutoff summed along a word: `2 (s + ℓ m) + ℓ ≤ ℓ n`. -/
theorem word_upper {B : Finset ℕ} {n m : ℕ} (hup : ∀ a ∈ B, 2 * (a + m) < n) :
    ∀ w : List ℕ, (∀ a ∈ w, a ∈ B) → 2 * (w.sum + w.length * m) + w.length ≤ w.length * n
  | [], _ => by simp
  | a :: w, hw => by
    have ha := hup a (hw a (List.mem_cons_self ..))
    have ih := word_upper hup w (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, List.sum_cons]
    nlinarith

/-- Lower cutoff summed along a word: `ℓ (n+1) ≤ J s`. -/
theorem word_lower {B : Finset ℕ} {n J : ℕ} (hlow : ∀ a ∈ B, n < J * a) :
    ∀ w : List ℕ, (∀ a ∈ w, a ∈ B) → w.length * (n + 1) ≤ J * w.sum
  | [], _ => by simp
  | a :: w, hw => by
    have ha := hlow a (hw a (List.mem_cons_self ..))
    have ih := word_lower hlow w (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, List.sum_cons]
    nlinarith

/-- Lemma 11: the target `1` is avoided in the fibre of `n mod (q+1)`. -/
theorem model_avoids {n q J : ℕ} {B : Finset ℕ} (hn : 0 < n)
    (hlow : ∀ a ∈ B, n < J * a) (hup : ∀ a ∈ B, 2 * (a + (q + 1)) < n)
    (hexcl : ∀ w : List ℕ, (∀ a ∈ w, a ∈ B) → 3 ≤ w.length → w.length ≤ J →
      ∀ k ≤ w.length, w.sum + k * (q + 1) ≠ n) :
    (1 : ℝ) ∉ model n q B (n : ZMod (q + 1)) := by
  intro h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨p, ⟨w, hw, hs, hl⟩, hg, hx⟩ := mem_model.1 h
  obtain ⟨hx1, hx2⟩ := hx
  rw [div_le_one hnR] at hx1
  rw [one_le_div hnR] at hx2
  rw [← hs] at hx1 hx2 hg
  rw [← hl] at hx2
  have hsn : w.sum ≤ n := by exact_mod_cast hx1
  have hns : n ≤ w.sum + w.length * (q + 1) := by exact_mod_cast hx2
  have hU := word_upper hup w hw
  have hL := word_lower hlow w hw
  have h3 : 3 ≤ w.length := by
    by_contra hc
    push Not at hc
    generalize w.length = ℓ at hU hns hc
    interval_cases ℓ <;> omega
  have hJ : w.length ≤ J := by
    by_contra hc
    push Not at hc
    have : J * w.sum ≤ J * n := Nat.mul_le_mul_left _ hsn
    nlinarith
  have hmod : w.sum ≡ n [MOD (q + 1)] := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hg
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hsn).1 hmod
  have hkl : k ≤ w.length := by
    by_contra hc
    push Not at hc
    have h1 : (w.length + 1) * (q + 1) ≤ k * (q + 1) := Nat.mul_le_mul_right _ hc
    have h2 : (q + 1) * k = k * (q + 1) := Nat.mul_comm _ _
    have e1 : n = w.sum + k * (q + 1) := by omega
    nlinarith
  apply hexcl w hw h3 hJ k hkl
  have : n - w.sum = (q + 1) * k := hk
  have : (q + 1) * k = k * (q + 1) := Nat.mul_comm _ _
  omega

/-- Lemma 12: `prefixMass ≥ |B|/n`, via disjoint half-open intervals `[a/n, (a+m)/n)`. -/
theorem model_mass {n q : ℕ} {B : Finset ℕ} {d : ℝ} (hn : 0 < n)
    (hB : ∀ a ∈ B, ((a + (q + 1) : ℕ) : ℝ) ≤ d * n) :
    (B.card : ℝ) / n ≤ prefixMass (model n q B) d := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set m : ℕ := q + 1 with hm
  have hmR : (0 : ℝ) < m := by positivity
  -- fibre bound
  have hfib : ∀ g : ZMod m,
      ((B.filter fun a => ((a : ℕ) : ZMod m) = g).card : ℝ) * ((m : ℝ) / n) ≤
        intervalMass (model n q B g) d := by
    intro g
    set Bg := B.filter fun a => ((a : ℕ) : ZMod m) = g
    let f : ℕ → Set ℝ := fun a => Ico ((a : ℝ) / n) (((a : ℝ) + m) / n)
    have hsub : (⋃ a ∈ Bg, f a) ⊆ model n q B g ∩ Icc 0 d := by
      intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨a, ha, hx⟩ := hx
      obtain ⟨haB, hag⟩ := Finset.mem_filter.1 ha
      have hx' : (a : ℝ) / n ≤ x ∧ x < ((a : ℝ) + m) / n := hx
      refine ⟨mem_model.2 ⟨(a, 1), ⟨[a], by simpa using haB, by simp, by simp⟩, hag, ?_⟩, ?_⟩
      · simp only [piece, mem_Icc, Nat.cast_one, one_mul]
        exact ⟨hx'.1, hx'.2.le⟩
      · refine ⟨le_trans (by positivity) hx'.1, ?_⟩
        have hb := hB a haB
        push_cast at hb
        have : ((a : ℝ) + m) / n ≤ d := by
          rw [div_le_iff₀ hnR]; linarith
        linarith [hx'.2]
    have hdisj : PairwiseDisjoint (↑Bg : Set ℕ) f := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      have hab' : (a : ZMod m) = (b : ZMod m) := ha'.trans hb'.symm
      have key : ∀ u v : ℕ, u < v → (u : ZMod m) = (v : ZMod m) →
          Disjoint (f u) (f v) := by
        intro u v huv he
        have hmod : u ≡ v [MOD m] := (ZMod.natCast_eq_natCast_iff' _ _ _).1 he
        have hdvd := (Nat.modEq_iff_dvd' huv.le).1 hmod
        have hle : m ≤ v - u := Nat.le_of_dvd (by omega) hdvd
        have huv' : u + m ≤ v := by omega
        have huvR : (u : ℝ) + m ≤ v := by exact_mod_cast huv'
        rw [Set.disjoint_left]
        intro x hxu hxv
        have h1 : x < ((u : ℝ) + m) / n := hxu.2
        have h2 : (v : ℝ) / n ≤ x := hxv.1
        have : ((u : ℝ) + m) / n ≤ (v : ℝ) / n := div_le_div_of_nonneg_right huvR hnR.le
        linarith
      rcases lt_or_gt_of_ne hab with h | h
      · exact key a b h hab'
      · exact (key b a h hab'.symm).symm
    have hmeas : ∀ a ∈ Bg, MeasurableSet (f a) := fun _ _ => measurableSet_Ico
    have hvol : volume (⋃ a ∈ Bg, f a) = ∑ a ∈ Bg, volume (f a) :=
      measure_biUnion_finset hdisj hmeas
    have hfin : volume (model n q B g ∩ Icc 0 d) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
    have hreal : (volume (⋃ a ∈ Bg, f a)).toReal = (Bg.card : ℝ) * ((m : ℝ) / n) := by
      rw [hvol, ENNReal.toReal_sum (fun a _ => by simp [f, Real.volume_Ico])]
      have : ∀ a ∈ Bg, (volume (f a)).toReal = (m : ℝ) / n := by
        intro a _
        simp only [f, Real.volume_Ico]
        rw [ENNReal.toReal_ofReal]
        · ring
        · rw [← sub_div]; apply div_nonneg <;> [linarith; exact hnR.le]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [← hreal]
    exact ENNReal.toReal_mono hfin (measure_mono hsub)
  -- sum over fibres
  have hcard : (B.card : ℝ) = ∑ g : ZMod m, ((B.filter fun a => ((a : ℕ) : ZMod m) = g).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun a : ℕ => ((a : ℕ) : ZMod m))
      (t := Finset.univ) (fun a _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    push_cast
    rfl
  unfold prefixMass
  rw [ZMod.card, le_div_iff₀ hmR]
  calc (B.card : ℝ) / n * m
      = ∑ g : ZMod m, ((B.filter fun a => ((a : ℕ) : ZMod m) = g).card : ℝ) * ((m : ℝ) / n) := by
        rw [← Finset.sum_mul, ← hcard]; ring
    _ ≤ ∑ g : ZMod m, intervalMass (model n q B g) d := Finset.sum_le_sum fun g _ => hfib g

/-- Lemma 13: an optimizer exists, and no word over it sums to `n`. -/
theorem exists_optimizer (d : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ⌊d * n⌋₊ ∧ AvoidsRepeatedSum n A ∧
      A.card = repeatedAvoidanceCard ⌊d * n⌋₊ n := by
  classical
  unfold repeatedAvoidanceCard
  have hne : ((Finset.Icc 1 ⌊d * n⌋₊).powerset.filter (AvoidsRepeatedSum n)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    simp only [AvoidsRepeatedSum, Finset.coe_empty, AddSubmonoid.closure_empty,
      AddSubmonoid.mem_bot]
    omega
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hA
  exact ⟨A, Finset.mem_powerset.1 hA1, hA2, heq.symm⟩

theorem word_sum_ne {n : ℕ} {A : Finset ℕ} (hav : AvoidsRepeatedSum n A) {w : List ℕ}
    (hw : ∀ a ∈ w, a ∈ A) : w.sum ≠ n := by
  intro h
  apply hav
  rw [← h]
  exact list_sum_mem fun a ha => AddSubmonoid.subset_closure (hw a ha)

/-! ## Lemma 14: assembly -/

/-- Lemma 14 relative to the deletion interface (no `sorry` in this proof), with the bound on the
modulus `q + 1`, which depends only on `d` and `ε`. -/
theorem bounded_bridge_of_lemma9 (h9 : Lemma9Statement) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ Q N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ∃ q : ℕ, q + 1 ≤ Q ∧ ∃ Ω : ZMod (q + 1) → Set ℝ,
        TargetAdmissible Ω (n : ZMod (q + 1)) ∧ gNorm d n ≤ prefixMass Ω d + ε := by
  set e : ℝ := min ε 1 with he_def
  have he : 0 < e := lt_min hε one_pos
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨J, hJ⟩ := exists_nat_ge (max 3 (8 / e))
  have hJ3 : 3 ≤ J := by exact_mod_cast (le_max_left _ _).trans hJ
  have hJe : 8 / e ≤ J := (le_max_right _ _).trans hJ
  have hJpos : (0 : ℝ) < J := by positivity
  set η : ℝ := e / (8 * (((J : ℝ) + 1) ^ 2 * ((J : ℝ) + 1))) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨Q, -, hQ⟩ := h9 J hJ3 η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (8 * ((Q : ℝ) + 1) / e)
  refine ⟨Q, N₀, fun n hnN hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hQn : (Q : ℝ) + 1 ≤ e * n / 8 := by
    have h1 : 8 * ((Q : ℝ) + 1) / e ≤ n := hN₀.trans (by exact_mod_cast hnN)
    rw [div_le_iff₀ he] at h1
    linarith
  obtain ⟨A, hAsub, hAav, hAcard⟩ := exists_optimizer d hn
  have hdn : d * n ≤ n / 2 := by nlinarith
  have hAel : ∀ a ∈ A, 1 ≤ a ∧ 2 * a ≤ n := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (hAsub ha)
    refine ⟨h1, ?_⟩
    have : (a : ℝ) ≤ d * n :=
      (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
    have : ((2 * a : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  -- Step 2: small generators
  set A₀ := A.filter fun a => n < J * a with hA₀_def
  have hA₀card : (A.card : ℝ) ≤ A₀.card + e * n / 8 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun a => n < J * a)
    have hsmall : (A.filter fun a => ¬ n < J * a).card ≤ n / J := by
      calc (A.filter fun a => ¬ n < J * a).card ≤ (Finset.Icc 1 (n / J)).card := by
            apply Finset.card_le_card
            intro a ha
            obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
            refine Finset.mem_Icc.2 ⟨(hAel a ha1).1, ?_⟩
            rw [Nat.le_div_iff_mul_le (by omega)]
            push Not at ha2
            linarith [Nat.mul_comm J a]
        _ = n / J := by simp
    have h1 : ((n / J : ℕ) : ℝ) ≤ (n : ℝ) / J := Nat.cast_div_le
    have h2 : (n : ℝ) / J ≤ e * n / 8 := by
      rw [div_le_iff₀ hJpos]
      rw [div_le_iff₀ he] at hJe
      nlinarith
    have h3 : (A.card : ℝ) = A₀.card + (A.filter fun a => ¬ n < J * a).card := by
      rw [← hsplit, Nat.cast_add]
    have h4 : ((A.filter fun a => ¬ n < J * a).card : ℝ) ≤ ((n / J : ℕ) : ℝ) := by
      exact_mod_cast hsmall
    linarith
  have hA₀el : ∀ a ∈ A₀, 1 ≤ a ∧ 2 * a ≤ n := fun a ha => hAel a (Finset.mem_filter.1 ha).1
  have hA₀words : ∀ w : List ℕ, (∀ a ∈ w, a ∈ A₀) → 3 ≤ w.length → w.length ≤ J →
      w.sum ≠ n := fun w hw _ _ =>
    word_sum_ne hAav fun a ha => (Finset.mem_filter.1 (hw a ha)).1
  -- Step 3: shifted-sum deletion (Lemma 9)
  obtain ⟨m, hm1, hmQ, B₀, hB₀A, hB₀card, hexcl⟩ := hQ n hn A₀ hA₀el hA₀words
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hPη : ((J : ℝ) + 1) ^ 2 * η * ((J : ℝ) + 1) * n = e * n / 8 := by
    rw [hη_def]; field_simp
  rw [hPη] at hB₀card
  -- Step 4: upper boundary
  set B := B₀.filter fun a => ((a + (q + 1) : ℕ) : ℝ) < d * n with hB_def
  have hBcard : (B₀.card : ℝ) ≤ B.card + e * n / 8 := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := B₀)
      (fun a => ((a + (q + 1) : ℕ) : ℝ) < d * n)
    set D := ⌊d * n⌋₊
    have hbig : (B₀.filter fun a => ¬ ((a + (q + 1) : ℕ) : ℝ) < d * n).card ≤ q + 2 := by
      calc (B₀.filter fun a => ¬ ((a + (q + 1) : ℕ) : ℝ) < d * n).card
          ≤ (Finset.Icc (D - (q + 1)) D).card := by
            apply Finset.card_le_card
            intro a ha
            obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
            have haA : a ∈ A := (Finset.mem_filter.1 (hB₀A ha1)).1
            have haD : a ≤ D := (Finset.mem_Icc.1 (hAsub haA)).2
            push Not at ha2
            have : D ≤ a + (q + 1) := Nat.floor_le_of_le ha2
            exact Finset.mem_Icc.2 ⟨by omega, haD⟩
        _ ≤ q + 2 := by simp; omega
    have h3 : (B₀.card : ℝ) = B.card +
        (B₀.filter fun a => ¬ ((a + (q + 1) : ℕ) : ℝ) < d * n).card := by
      rw [← hsplit, Nat.cast_add]
    have h4 : ((B₀.filter fun a => ¬ ((a + (q + 1) : ℕ) : ℝ) < d * n).card : ℝ) ≤ q + 2 := by
      exact_mod_cast hbig
    have h5 : ((q : ℝ) + 1) ≤ Q := by exact_mod_cast hmQ
    linarith
  -- Step 5: the model
  have hBA₀ : ∀ a ∈ B, a ∈ A₀ := fun a ha => hB₀A (Finset.mem_filter.1 ha).1
  have hB1 : ∀ a ∈ B, 1 ≤ a := fun a ha => (hA₀el a (hBA₀ a ha)).1
  have hlow : ∀ a ∈ B, n < J * a := fun a ha => (Finset.mem_filter.1 (hBA₀ a ha)).2
  have hup : ∀ a ∈ B, 2 * (a + (q + 1)) < n := by
    intro a ha
    have h := (Finset.mem_filter.1 ha).2
    have : ((2 * (a + (q + 1)) : ℕ) : ℝ) < n := by push_cast at h ⊢; linarith
    exact_mod_cast this
  have hexclB : ∀ w : List ℕ, (∀ a ∈ w, a ∈ B) → 3 ≤ w.length → w.length ≤ J →
      ∀ k ≤ w.length, w.sum + k * (q + 1) ≠ n := fun w hw =>
    hexcl w fun a ha => (Finset.mem_filter.1 (hw a ha)).1
  have hmassB : ∀ a ∈ B, ((a + (q + 1) : ℕ) : ℝ) ≤ d * n :=
    fun a ha => (Finset.mem_filter.1 ha).2.le
  refine ⟨q, hmQ, model n q B, ⟨fun g t ht => model_nonneg n q B g t ht,
    fun g => model_closed hn q hB1 g, model_origin n q B,
    fun g h s t hs ht => model_additive n q B g h s t hs ht,
    model_avoids hn hlow hup hexclB⟩, ?_⟩
  have hmass := model_mass (d := d) hn hmassB
  unfold gNorm
  rw [← hAcard, div_le_iff₀ hnR]
  have : (B.card : ℝ) ≤ prefixMass (model n q B) d * n := by
    rwa [div_le_iff₀ hnR] at hmass
  nlinarith

theorem bridge_of_lemma9 (h9 : Lemma9Statement) : DiscreteModelBridge := by
  intro d hd hd2 ε hε
  obtain ⟨_, N, h⟩ := bounded_bridge_of_lemma9 h9 hd hd2 hε
  refine ⟨N, fun n hnN hn => ?_⟩
  obtain ⟨q, -, Ω, hΩ⟩ := h n hnN hn
  exact ⟨q, Ω, hΩ⟩

/-- The single-removal bridge with a bounded modulus (`prop:bridge`). -/
theorem boundedModelBridge {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∃ q : ℕ, q + 1 ≤ Q ∧ ∃ Ω : ZMod (q + 1) → Set ℝ,
      TargetAdmissible Ω (n : ZMod (q + 1)) ∧ gNorm d n ≤ prefixMass Ω d + ε :=
  bounded_bridge_of_lemma9 lemma9_shifted_deletion hd hd2 hε

/-- The target theorem. -/
theorem discreteModelBridge : DiscreteModelBridge :=
  bridge_of_lemma9 lemma9_shifted_deletion

end Erdos361.Closure

#print axioms Erdos361.Closure.discreteModelBridge
#print axioms Erdos361.Closure.bridge_of_lemma9
#print axioms Erdos361.Closure.lemma9_shifted_deletion
#print axioms Erdos361.Closure.lemma2A_few_low_degree
#print axioms Erdos361.Closure.lemma2B_restrict
#print axioms Erdos361.Closure.lemma3_cycle_count
#print axioms Erdos361.Closure.lemma4_cycle_removal
#print axioms Erdos361.Closure.lemma5_arith_removal
#print axioms Erdos361.Closure.lemma6_fourier
#print axioms Erdos361.Closure.lemma7_almost_period
#print axioms Erdos361.Closure.lemma8_common_period
#print axioms Erdos361.Closure.model_closed
#print axioms Erdos361.Closure.model_avoids
#print axioms Erdos361.Closure.model_mass
#print axioms Erdos361.Closure.exists_optimizer
#print axioms Erdos361.Closure.lemma1_regularity

example : Erdos361.Final.DiscreteModelBridge := Erdos361.Closure.discreteModelBridge
