module
-- W8EX port: verbatim copy of `CoreJia.ReturnIdeal` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.PaperArithmetic

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual w8ex_returning set and safe ideal of the original model.

This file constructs the P/J decomposition used in §188 from `Model` itself.
It does not assert the common-phase ordinary lower bound or M1S, and therefore
does not eliminate the `ScalarAssembly` parameter.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

namespace Model
variable {q ℓ : ℕ} [NeZero q]

def _root_.CoreJia.Model.w8ex_returning (X : Model q ℓ) (g : ZMod q) : Set ℝ :=
  {t | t ∈ X.layers 0 g ∧ 1 - t ∈ X.layers 0 (X.eta - g)}

def _root_.CoreJia.Model.w8ex_safeIdeal (X : Model q ℓ) (g : ZMod q) : Set ℝ :=
  {t | t ∈ X.layers 0 g ∧ 1 - t ∉ X.layers 0 (X.eta - g)}

def _root_.CoreJia.Model.w8ex_returningLayer (X : Model q ℓ) (i : ℕ) (g : ZMod q) : Set ℝ :=
  X.layers i g ∩ X.w8ex_returning g

def _root_.CoreJia.Model.w8ex_safeLayer (X : Model q ℓ) (i : ℕ) (g : ZMod q) : Set ℝ :=
  X.layers i g ∩ X.w8ex_safeIdeal g

def _root_.CoreJia.Model.w8ex_returningLayerMass (X : Model q ℓ) (i : ℕ) : ℝ :=
  prefixMass (X.w8ex_returningLayer i) X.d

def _root_.CoreJia.Model.w8ex_safeLayerMass (X : Model q ℓ) (i : ℕ) : ℝ :=
  prefixMass (X.w8ex_safeLayer i) X.d

def _root_.CoreJia.Model.w8ex_safeMass (X : Model q ℓ) : ℝ := prefixMass X.w8ex_safeIdeal X.d

/-- The integral of the actual grade on P, written as a finite layer sum. -/
def _root_.CoreJia.Model.w8ex_returnRankMass (X : Model q ℓ) : ℝ :=
  (∑ i ∈ Finset.range ℓ, X.w8ex_returningLayerMass i) - X.w8ex_returningLayerMass 0


end Model

variable {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)

theorem returning_closed (g : ZMod q) : IsClosed (X.w8ex_returning g) := by
  exact by exact (X.valid.closed 0 (Nat.zero_le _) g).inter
             ((X.valid.closed 0 (Nat.zero_le _) (X.eta - g)).preimage
               (continuous_const.sub continuous_id))

theorem safeIdeal_measurable (g : ZMod q) : MeasurableSet (X.w8ex_safeIdeal g) := by
  exact (X.valid.closed 0 (Nat.zero_le _) g).measurableSet.inter
    (((X.valid.closed 0 (Nat.zero_le _) (X.eta - g)).preimage
      (continuous_const.sub continuous_id)).measurableSet.compl)

theorem returningLayer_closed {i : ℕ} (hi : i ≤ ℓ - 1) (g : ZMod q) :
    IsClosed (X.w8ex_returningLayer i g) :=
  (X.valid.closed i hi g).inter (returning_closed X g)

theorem safeLayer_measurable {i : ℕ} (hi : i ≤ ℓ - 1) (g : ZMod q) :
    MeasurableSet (X.w8ex_safeLayer i g) :=
  (X.valid.closed i hi g).measurableSet.inter (safeIdeal_measurable X g)

/-- The original TOP is contained in J pointwise, including all atoms. -/
theorem top_subset_safeIdeal (g : ZMod q) :
    X.layers (ℓ - 1) g ⊆ X.w8ex_safeIdeal g := by
  intro t ht
  refine ⟨X.valid.nested 0 (ℓ - 1) (Nat.zero_le _) le_rfl g ht, ?_⟩
  intro hret
  have h := X.valid.additive (ℓ - 1) 0 le_rfl (Nat.zero_le _)
    g (X.eta - g) t (1 - t) ht hret
  have hg : g + (X.eta - g) = X.eta := by abel
  have ht1 : t + (1 - t) = 1 := by ring
  rw [Nat.add_zero, min_self, hg, ht1] at h
  exact X.valid.avoids h

/-- Safe points remain safe under addition of any actual bottom point. -/
theorem safeIdeal_add_bottom {g k : ZMod q} {s t : ℝ}
    (hs : s ∈ X.w8ex_safeIdeal g) (ht : t ∈ X.layers 0 k) :
    s + t ∈ X.w8ex_safeIdeal (g + k) := by
  refine ⟨?_, ?_⟩
  · simpa using X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _)
      g k s t hs.1 ht
  · intro hret
    have h := X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _)
      k (X.eta - (g + k)) t (1 - (s + t)) ht hret
    have hg : k + (X.eta - (g + k)) = X.eta - g := by abel
    have ht1 : t + (1 - (s + t)) = 1 - s := by ring
    apply hs.2
    simpa [hg, ht1] using h

theorem safeIdeal_add {g k : ZMod q} {s t : ℝ}
    (hs : s ∈ X.w8ex_safeIdeal g) (ht : t ∈ X.w8ex_safeIdeal k) :
    s + t ∈ X.w8ex_safeIdeal (g + k) := safeIdeal_add_bottom X hs ht.1

/-- The actual forbidden target never belongs to J. -/
theorem target_not_mem_safeIdeal : (1 : ℝ) ∉ X.w8ex_safeIdeal X.eta := by
  intro h
  apply h.2
  simpa using X.valid.origin


theorem layer_eq_returning_union_safe {i : ℕ} (hi : i ≤ ℓ - 1) (g : ZMod q) :
    X.layers i g = X.w8ex_returningLayer i g ∪ X.w8ex_safeLayer i g := by
  ext t
  constructor
  · intro ht
    have hb := X.valid.nested 0 i (Nat.zero_le _) hi g ht
    by_cases hc : 1 - t ∈ X.layers 0 (X.eta - g)
    · exact Or.inl ⟨ht, hb, hc⟩
    · exact Or.inr ⟨ht, hb, hc⟩
  · rintro (h | h) <;> exact h.1

theorem returningLayer_disjoint_safeLayer (i : ℕ) (g : ZMod q) :
    Disjoint (X.w8ex_returningLayer i g) (X.w8ex_safeLayer i g) := by
  apply Set.disjoint_left.mpr
  intro t hp hj
  exact hj.2.2 hp.2.2

theorem intervalMass_returning_add_safe {i : ℕ} (hi : i ≤ ℓ - 1)
    (g : ZMod q) :
    intervalMass (X.layers i g) X.d =
      intervalMass (X.w8ex_returningLayer i g) X.d + intervalMass (X.w8ex_safeLayer i g) X.d := by
  have hparts : X.layers i g ∩ Icc 0 X.d =
      (X.w8ex_returningLayer i g ∩ Icc 0 X.d) ∪ (X.w8ex_safeLayer i g ∩ Icc 0 X.d) := by
    rw [layer_eq_returning_union_safe X hi g]
    ext t
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have hdis : Disjoint (X.w8ex_returningLayer i g ∩ Icc 0 X.d)
      (X.w8ex_safeLayer i g ∩ Icc 0 X.d) :=
    (returningLayer_disjoint_safeLayer X i g).mono Set.inter_subset_left Set.inter_subset_left
  unfold intervalMass
  rw [hparts, measure_union hdis ((safeLayer_measurable X hi g).inter measurableSet_Icc),
    ENNReal.toReal_add (intervalMass_lt_top (X.w8ex_returningLayer i g) X.d).ne
      (intervalMass_lt_top (X.w8ex_safeLayer i g) X.d).ne]

theorem layerMass_returning_add_safe {i : ℕ} (hi : i ≤ ℓ - 1) :
    prefixMass (X.layers i) X.d = X.w8ex_returningLayerMass i + X.w8ex_safeLayerMass i := by
  unfold Model.w8ex_returningLayerMass Model.w8ex_safeLayerMass prefixMass
  simp_rw [intervalMass_returning_add_safe X hi]
  rw [Finset.sum_add_distrib, add_div]



theorem safeLayerMass_le (i : ℕ) : X.w8ex_safeLayerMass i ≤ X.w8ex_safeMass := by
  exact prefixMass_subset (fun _ => Set.inter_subset_right) X.d

theorem topMass_le_safeMass : X.topMass ≤ X.w8ex_safeMass :=
  prefixMass_subset (top_subset_safeIdeal X) X.d

theorem safeMass_pos_of_topMass_pos (htop : 0 < X.topMass) : 0 < X.w8ex_safeMass :=
  htop.trans_le (topMass_le_safeMass X)





end Shortcut.W8EX.CoreJia

