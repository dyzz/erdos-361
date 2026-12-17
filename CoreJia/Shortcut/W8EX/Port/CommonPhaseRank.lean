module
-- W8EX port: verbatim copy of `CoreJia.CommonPhaseRank` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.PhaseOrdinary

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! The common-phase rank price for the actual original model.
Every source set, the ideal J and the supremum are constructed from X.
No rank-payment inequality is supplied as an input.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

variable {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)

theorem returning_top_empty (g : ZMod q) : X.w8ex_returningLayer (ℓ-1) g = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  exact (top_subset_safeIdeal X g ht.1).2 ht.2.2

theorem returningLayerMass_top : X.w8ex_returningLayerMass (ℓ-1) = 0 := by
  simp [Model.w8ex_returningLayerMass, prefixMass, intervalMass, returning_top_empty X]

/-- Exact finite layer-cake identity: the w8ex_returning TOP is actually empty,
so the full w8ex_returning rank is precisely the middle-layer sum. -/
theorem returnRankMass_eq_middle : X.w8ex_returnRankMass =
    ∑ i : Fin (ℓ-2), X.w8ex_returningLayerMass (i.val+1) := by
  have hlarge := X.large
  have hlen : ℓ = (ℓ-2)+1+1 := by omega
  have htop : (ℓ-2)+1 = ℓ-1 := by omega
  have hsum : (∑ i ∈ Finset.range ℓ, X.w8ex_returningLayerMass i) =
      X.w8ex_returningLayerMass 0 +
        (∑ i ∈ Finset.range (ℓ-2), X.w8ex_returningLayerMass (i+1)) +
          X.w8ex_returningLayerMass (ℓ-1) := by
    rw [show Finset.range ℓ = Finset.range ((ℓ-2)+1+1) from congrArg Finset.range hlen,
      Finset.sum_range_succ, Finset.sum_range_succ']
    rw [htop]
    ring
  unfold Model.w8ex_returnRankMass
  rw [hsum, returningLayerMass_top X]
  rw [← Fin.sum_univ_eq_sum_range]
  ring

omit [NeZero q] in
private theorem phase_words_mono {K L : Set (ℝ × ZMod q)} (hKL : K ⊆ L)
    (n : ℕ) : PositiveCompactCompletion.words K n ⊆ PositiveCompactCompletion.words L n := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rintro p ⟨u,hu,v,hv,rfl⟩
    exact ⟨u,hKL hu,v,ih hv,rfl⟩

/-- Actual disjoint phase strips of each w8ex_returning layer inherit the complete
all-word phase exclusion; the SAME ideal J is present at every frequency. -/
theorem rank_phase_words_avoid (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (N n : ℕ) :
    ((1 : ℝ),X.eta) ∉ PositiveCompactCompletion.words
      {p : ℝ × ZMod q | p.1 ∈ PhaseOrdinary.source X 1
        (fun i : Fin (ℓ-2) => X.w8ex_returningLayer (i.val+1)) α N p.2} n := by
  have hlarge := X.large
  have hR : 0 < ℓ-2 := by omega
  have he : (ℓ-2)+1 = ℓ-1 := by omega
  let J : Set (ℝ × ZMod q) := {p | p.1 ∈ X.w8ex_safeIdeal p.2}
  have hsub : {p : ℝ × ZMod q | p.1 ∈ PhaseOrdinary.source X 1
        (fun i : Fin (ℓ-2) => X.w8ex_returningLayer (i.val+1)) α N p.2} ⊆
      J ∪ CommonPhaseWords.selected X.layers (ℓ-2) α (N : ℤ) := by
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      right
      simp only [PhaseOrdinary.strip, PhaseMeasure.scaledWindow, PhaseMeasure.window,
        mem_inter_iff, mem_ofPred_eq, mem_Ioo, mul_one] at hi
      have hphase := hi.2
      change α*(i.val : ℝ)/(ℓ-2 : ℕ) < _ ∧
        _ < α*((i.val : ℝ)+1)/(ℓ-2 : ℕ) at hphase
      refine ⟨i.val+1, by omega, hi.1.1, ?_, ?_⟩
      · have hlo : 0 ≤ α*(i.val : ℝ)/(ℓ-2 : ℕ) := by positivity
        simpa only [Int.cast_natCast] using hlo.trans_lt hphase.1
      · simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using hphase.2
  have hnest : ∀ i, i ≤ (ℓ-2)+1 → ∀ g, X.layers i g ⊆ X.layers 0 g := by
    intro i hi g
    exact X.valid.nested 0 i (Nat.zero_le _) (by simpa only [he] using hi) g
  have hadd : ∀ i j, i ≤ (ℓ-2)+1 → j ≤ (ℓ-2)+1 → ∀ g h s t,
      s ∈ X.layers i g → t ∈ X.layers j h →
        s+t ∈ X.layers (min (i+j) ((ℓ-2)+1)) (g+h) := by
    simpa only [he] using X.valid.additive
  have hmiss : (1 : ℝ) ∉ X.layers ((ℓ-2)+1) X.eta := by
    simpa only [he] using X.valid.avoids
  have hsafe := CommonPhaseWords.all_words_avoid (N := (N : ℤ)) hR hα hα1 X.valid.origin hnest hadd
    (J := J) (fun _ hp => hp.1)
    (fun p hp r hr => safeIdeal_add_bottom X hp hr)
    X.eta hmiss (target_not_mem_safeIdeal X) n
  exact fun hp => hsafe (phase_words_mono hsub n hp)

/-- Full same-J common-phase ordinary output, on every original finite
cyclic label group and every original target and cutoff. -/
theorem same_ideal_rank_price :
    X.w8ex_safeMass + X.w8ex_returnRankMass / ((ℓ-2 : ℕ) : ℝ) ≤ X.ordinary := by
  have hlarge := X.large
  have hR : 0 < ℓ-2 := by omega
  let B : Fin (ℓ-2) → ZMod q → Set ℝ := fun i => X.w8ex_returningLayer (i.val+1)
  have hB (i : Fin (ℓ-2)) (g : ZMod q) : MeasurableSet (B i g) :=
    (returningLayer_closed X (by have := i.isLt; omega) g).measurableSet
  have hBJ (i : Fin (ℓ-2)) (g : ZMod q) : Disjoint (B i g) (X.w8ex_safeIdeal g) := by
    apply Set.disjoint_left.mpr
    intro t hp hj
    exact hj.2 hp.2.2
  have h := PhaseOrdinary.finite_phase_price hR X 1 (by norm_num) le_rfl B hB hBJ
    (rank_phase_words_avoid X)
  have he : (∑ i, prefixMass (B i) X.d) = X.w8ex_returnRankMass := by
    simpa only [B, Model.w8ex_returningLayerMass] using (returnRankMass_eq_middle X).symm
  rw [he] at h
  simpa only [one_div, mul_comm (↑(ℓ-2) : ℝ)⁻¹, ← div_eq_mul_inv] using h

/-- The geometric rank hypothesis of FRAME is now proved from the original
model, with its own J and its own actual ordinary supremum. -/
theorem returnRankMass_le_ordinary :
    X.w8ex_returnRankMass ≤ ((ℓ : ℝ)-2) * (X.ordinary-X.w8ex_safeMass) := by
  have hlarge := X.large
  have hR : (0 : ℝ) < ((ℓ-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < ℓ-2 by omega)
  have h := (div_le_iff₀ hR).mp
    (show X.w8ex_returnRankMass / ((ℓ-2 : ℕ) : ℝ) ≤ X.ordinary-X.w8ex_safeMass by
      linarith [same_ideal_rank_price X])
  rw [Nat.cast_sub (show 2 ≤ ℓ by omega), Nat.cast_ofNat] at h
  nlinarith

/-- Direct original middle-layer payment, retaining all ℓ−2 layers and the
original group normalization. This is not an assumed rank-frame input. -/
theorem middle_layer_sum_le_ordinary :
    (∑ i : Fin (ℓ-2), prefixMass (X.layers (i.val+1)) X.d) ≤
      ((ℓ : ℝ)-2) * X.ordinary := by
  have hlarge := X.large
  have hsplit : (∑ i : Fin (ℓ-2), prefixMass (X.layers (i.val+1)) X.d) =
      X.w8ex_returnRankMass + ∑ i : Fin (ℓ-2), X.w8ex_safeLayerMass (i.val+1) := by
    rw [returnRankMass_eq_middle X, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact layerMass_returning_add_safe X (by have := i.isLt; omega)
  have hj : (∑ i : Fin (ℓ-2), X.w8ex_safeLayerMass (i.val+1)) ≤
      ((ℓ : ℝ)-2) * X.w8ex_safeMass := by
    calc
      (∑ i : Fin (ℓ-2), X.w8ex_safeLayerMass (i.val+1)) ≤ ∑ _i : Fin (ℓ-2), X.w8ex_safeMass :=
        Finset.sum_le_sum (fun _ _ => safeLayerMass_le X _)
      _ = ((ℓ : ℝ)-2) * X.w8ex_safeMass := by
        simp [Nat.cast_sub (show 2 ≤ ℓ by omega)]
  rw [hsplit]
  nlinarith [returnRankMass_le_ordinary X]


/-- Endpoint-and-middle frame on the original layers. All middle masses are
paid by the original ordinary supremum; both actual endpoint layers remain. -/
theorem middle_layer_frame :
    (ℓ : ℝ) * X.score X.d ≤
      ((ℓ : ℝ)-2) * X.ordinary + X.bottomMass + X.topMass := by
  have hlarge := X.large
  have hℓ : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  have hm : ℓ-1+1 = ℓ := by omega
  have hlen : ℓ = (ℓ-2)+1+1 := by omega
  have htop : (ℓ-2)+1 = ℓ-1 := by omega
  have hscore : (ℓ : ℝ) * X.score X.d =
      ∑ i ∈ Finset.range ℓ, prefixMass (X.layers i) X.d := by
    unfold Model.score layerMass
    rw [hm]
    field_simp [hℓ]
  have hsum : (∑ i ∈ Finset.range ℓ, prefixMass (X.layers i) X.d) =
      X.bottomMass +
        (∑ i : Fin (ℓ-2), prefixMass (X.layers (i.val+1)) X.d) + X.topMass := by
    rw [show Finset.range ℓ = Finset.range ((ℓ-2)+1+1) from congrArg Finset.range hlen,
      Finset.sum_range_succ, Finset.sum_range_succ']
    rw [htop, ← Fin.sum_univ_eq_sum_range]
    unfold Model.bottomMass Model.topMass
    ring
  rw [hscore, hsum]
  linarith [middle_layer_sum_le_ordinary X]



end Shortcut.W8EX.CoreJia



