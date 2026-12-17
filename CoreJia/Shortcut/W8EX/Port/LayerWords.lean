module
-- W8EX port: verbatim copy of `CoreJia.LayerWords` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.Basic

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract

theorem cap_add (m i k : ℕ) :
    min (min (k * i) m + i) m = min ((k + 1) * i) m := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Every repetition is permitted by the original capped addition law,
including the empty word and zero-time atoms. -/
theorem repeated_point {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)
    {i : ℕ} (hi : i ≤ ℓ - 1) {g : ZMod q} {t : ℝ}
    (ht : t ∈ X.layers i g) (k : ℕ) :
    (k : ℝ) * t ∈ X.layers (min (k * i) (ℓ - 1)) (k • g) := by
  induction k with
  | zero => simpa using X.valid.origin
  | succ k ih =>
    have h := X.valid.additive (min (k * i) (ℓ - 1)) i (Nat.min_le_right _ _) hi
      (k • g) g ((k : ℝ) * t) t ih ht
    simpa [cap_add, Nat.succ_eq_add_one, add_nsmul, Nat.cast_add, add_mul] using h

/-- Paper TWO's physical step: actual TOP emptiness excludes even isolated
lower-layer points when their repeated word reaches TOP within that window.
The TOP-empty premise is explicit, not inferred from TOP mass zero. -/
theorem no_point_of_top_empty {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)
    {i k : ℕ} (hi : i ≤ ℓ - 1) (hk : ℓ - 1 ≤ k * i)
    {T : ℝ} (hempty : ∀ g t, 0 ≤ t → t ≤ T → t ∉ X.layers (ℓ - 1) g)
    {g : ZMod q} {t : ℝ} (htop : (k : ℝ) * t ≤ T) : t ∉ X.layers i g := by
  intro ht
  have hn := X.valid.nonnegative i hi g t ht
  have hword := repeated_point X hi ht k
  rw [min_eq_right hk] at hword
  exact hempty (k • g) ((k : ℝ) * t) (mul_nonneg (Nat.cast_nonneg _) hn) htop hword

/-- Uniform real-interval version; no positive-measure or minimum hypothesis. -/
theorem prefix_empty_of_top_empty {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)
    {i k : ℕ} (hi : i ≤ ℓ - 1) (hk : ℓ - 1 ≤ k * i)
    {T : ℝ} (hempty : ∀ g t, 0 ≤ t → t ≤ T → t ∉ X.layers (ℓ - 1) g)
    (hwindow : (k : ℝ) * X.d ≤ T) :
    ∀ g, X.layers i g ∩ Icc 0 X.d = ∅ := by
  intro g
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro t ⟨ht, htd⟩
  exact no_point_of_top_empty X hi hk hempty
    ((mul_le_mul_of_nonneg_left htd.2 (Nat.cast_nonneg _)).trans hwindow) ht

/-- Exact small-window stair; all nonzero indices vanish, including endpoints. -/
theorem stair_small {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {d : ℝ} (hd : 0 ≤ d)
    (hsmall : d ≤ 1 / ((ℓ - 1 : ℕ) : ℝ)) : stair ℓ d = d / ℓ := by
  unfold stair
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [max_eq_right hd]
  · intro j hj hj0
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj0)
    have hden : (0 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdiv := div_le_div_of_nonneg_right hj1 hden
    exact max_eq_left (sub_nonpos.mpr (hsmall.trans hdiv))
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- Exact score after the physical empty-layer step, preserving original normalization. -/
theorem score_eq_three_layers {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)
    (hzero : ∀ i, 3 ≤ i → i < ℓ → prefixMass (X.layers i) X.d = 0) :
    X.score X.d = (X.bottomMass + prefixMass (X.layers 1) X.d +
      prefixMass (X.layers 2) X.d) / (ℓ : ℝ) := by
  have he : ℓ - 1 + 1 = ℓ := by have := X.large; omega
  have hs : (∑ i ∈ Finset.range 3, prefixMass (X.layers i) X.d) =
      ∑ i ∈ Finset.range ℓ, prefixMass (X.layers i) X.d := by
    apply Finset.sum_subset (Finset.range_mono (by have := X.large; omega))
    intro i hi hnot
    exact hzero i (by simpa using hnot) (Finset.mem_range.mp hi)
  unfold score layerMass
  rw [he, ← hs]
  simp [Finset.sum_range_succ, bottomMass]

/-- Zsmall's last physical-to-budget step. The source's Cap and empty-prefix
inputs stay explicit; the arithmetic and exact original score are proved. -/
theorem paid_of_two_low_layers {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)
    (hsmall : X.d ≤ 1 / ((ℓ - 1 : ℕ) : ℝ))
    (hzero : ∀ i, 3 ≤ i → i < ℓ → prefixMass (X.layers i) X.d = 0)
    {u : ℝ} (h1 : prefixMass (X.layers 1) X.d ≤ u)
    (h2 : prefixMass (X.layers 2) X.d ≤ u)
    (hcost : X.bottomMass + 2 * u ≤ X.d) : X.Paid := by
  apply paid_of_stair_dominates X
  rw [stair_small (by have := X.large; omega) X.positive.le hsmall,
    score_eq_three_layers X hzero]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg ℓ)
  linarith



end Shortcut.W8EX.CoreJia
