module
-- W8EX port: verbatim copy of `CoreJia.ClosedLayerCap` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.LowLayerOrdinary

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Closed-budget low-layer capacities for the original model.
The auxiliary model changes only its cutoff. Its layers, target, label group,
and ordinary candidates remain the same; prefix Lipschitz continuity returns
the estimate to the original cutoff, including the endpoint budget. -/
noncomputable section
open Set
namespace Shortcut.W8EX.CoreJia.ClosedLayerCap
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

/-- Monotonicity of the actual same-target ordinary supremum in the cutoff. -/
theorem ordinarySup_mono {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (η : Q) {a b : ℝ} (hb : 0 ≤ b) (hab : a ≤ b) :
    ordinarySup η a ≤ ordinarySup η b := by
  have hzero : (0 : ℝ) ≤ ordinarySup η b :=
    le_csSup (ordinaryValues_bdd η hb) (Or.inl rfl)
  apply csSup_le (s := ordinaryValues η a) ⟨0,Or.inl rfl⟩
  rintro x (rfl | ⟨Ω,hΩ,rfl⟩)
  · exact hzero
  · exact (prefixMass_mono Ω hab).trans
      (le_csSup (ordinaryValues_bdd η hb) (Or.inr ⟨Ω,hΩ,rfl⟩))

variable {q ℓ : ℕ} [NeZero q]

/-- The weak time budget `(r-1)d ≤ 1` is sufficient. All source atoms
remain in the original model; only auxiliary cutoffs approach `d` below. -/
theorem layer_mass_le_ordinary (X : Model q ℓ) {i r : ℕ}
    (hi : i ≤ ℓ-1) (hr : 1 ≤ r) (hgrade : ℓ-1 ≤ r*i)
    (htime : ((r-1 : ℕ) : ℝ)*X.d ≤ 1) :
    prefixMass (X.layers i) X.d ≤ X.ordinary := by
  by_cases hr1 : r=1
  · exact LowLayerOrdinary.layer_mass_le_ordinary X hi hr hgrade (by simp [hr1])
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := min (X.d/2) ε
  have hδ : 0<δ := lt_min (half_pos X.positive) hε
  have hδd : δ≤X.d/2 := min_le_left _ _
  have hδε : δ≤ε := min_le_right _ _
  have hdle : X.d-δ≤X.d := sub_le_self _ hδ.le
  let Y : Model q ℓ := { X with
    d := X.d-δ
    positive := by linarith [X.positive]
    half := hdle.trans X.half }
  have hrpos : (0 : ℝ)<((r-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0<r-1 by omega)
  have hstrict : ((r-1 : ℕ) : ℝ)*Y.d<1 := by
    change ((r-1 : ℕ) : ℝ)*(X.d-δ)<1
    have hdrop := mul_pos hrpos hδ
    nlinarith
  have hcap : prefixMass (X.layers i) (X.d-δ) ≤ ordinarySup X.eta (X.d-δ) :=
    LowLayerOrdinary.layer_mass_le_ordinary Y hi hr hgrade hstrict
  have hu : ordinarySup X.eta (X.d-δ) ≤ X.ordinary :=
    ordinarySup_mono X.eta X.positive.le hdle
  have hlip := prefixMass_lipschitz (X.layers i) hdle
  linarith


/-- Four letters pay every grade at least one quarter of TOP throughout
the closed one-third window. -/
theorem four_letter_cap (X : Model q ℓ) (hd : X.d ≤ 1/3) {i : ℕ}
    (hi : i ≤ ℓ-1) (hgrade : ℓ-1 ≤ 4*i) :
    prefixMass (X.layers i) X.d ≤ X.ordinary := by
  apply layer_mass_le_ordinary X hi (r := 4) (by norm_num) hgrade
  norm_num only [Nat.reduceSub,Nat.cast_ofNat]
  linarith

end Shortcut.W8EX.CoreJia.ClosedLayerCap

