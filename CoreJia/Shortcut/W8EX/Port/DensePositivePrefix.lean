module
-- W8EX port: verbatim copy of `CoreJia.DensePositivePrefix` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseBirthPrice
public import Shortcut.W8EX.Port.DenseWordBudget
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! The exact positive-mass head of the original finite layer family.
Only its masses are truncated. Actual zero-mass atoms remain in every set
and every word argument. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DensePositivePrefix
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open PrefixPrice DenseBirthPrice DenseWordBudget

variable {q ℓ : ℕ} [NeZero q]

def positiveHeight (X : Model q ℓ) : ℕ := by
  classical
  exact Nat.findGreatest (fun i => 0 < prefixMass (X.layers i) X.d) (ℓ-1)

theorem layer_mass_antitone (X : Model q ℓ) {i j : ℕ}
    (hij : i ≤ j) (hjm : j ≤ ℓ-1) :
    prefixMass (X.layers j) X.d  ≤  prefixMass (X.layers i) X.d :=
  prefixMass_subset (fun g => X.valid.nested i j hij hjm g) X.d

theorem height_le (X : Model q ℓ) : positiveHeight X ≤ ℓ-1 := by
  classical
  exact Nat.findGreatest_le _

theorem positive_below_height (X : Model q ℓ) {i : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ positiveHeight X) :
    0 < prefixMass (X.layers i) X.d := by
  classical
  have hJ : positiveHeight X ≠ 0 := by omega
  have hp : 0 < prefixMass (X.layers (positiveHeight X)) X.d :=
    Nat.findGreatest_of_ne_zero rfl hJ
  exact hp.trans_le (layer_mass_antitone X hij (height_le X))

theorem mass_zero_above (X : Model q ℓ) {i : ℕ}
    (hJi : positiveHeight X < i) (him : i ≤ ℓ-1) :
    prefixMass (X.layers i) X.d=0 := by
  classical
  have hp : ¬0 < prefixMass (X.layers i) X.d :=
    Nat.findGreatest_is_greatest hJi him
  exact le_antisymm (le_of_not_gt hp) (prefixMass_nonneg _ _)

/-- Extending the head with zero-mass layers leaves the original score exact. -/
theorem score_eq_cutoff (X : Model q ℓ) {p : ℕ}
    (hJp : positiveHeight X  ≤  p) (hp : p  ≤  ℓ-1) :
    (ℓ : ℝ)*X.score X.d = X.bottomMass+
      prefixSum (fun j => prefixMass (X.layers j) X.d) p := by
  have hs : prefixSum (fun j => prefixMass (X.layers j) X.d) p =
      prefixSum (fun j => prefixMass (X.layers j) X.d) (ℓ-1) := by
    unfold prefixSum
    apply Finset.sum_subset (Finset.range_mono hp)
    intro i hi hnot
    have him := Finset.mem_range.mp hi
    have hpi : p  ≤  i := by
      simpa only [Finset.mem_range,not_lt] using hnot
    exact mass_zero_above X (by omega) (by omega)
  rw [hs]
  exact score_eq_bottom_add_positive X

/-- The score identity retains the original bottom mass and denominator. -/
theorem score_eq_height (X : Model q ℓ) :
    (ℓ : ℝ)*X.score X.d = X.bottomMass+
      prefixSum (fun j => prefixMass (X.layers j) X.d) (positiveHeight X) :=
  score_eq_cutoff X le_rfl (height_le X)

/-- Repeating an actual positive head point bounds the height. The
cutoff condition includes equality, so a boundary atom is still excluded
physically by the conductor rather than removed from the family. -/
theorem height_mul_lt (X : Model q ℓ) {k : ℕ}
    (hwindow : ((k : ℝ)+1)*X.d ≤ 1)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    k*positiveHeight X < ℓ-1 := by
  by_cases hJ : positiveHeight X=0
  · rw [hJ,Nat.mul_zero]
    have := X.large
    omega
  · have hp := positive_below_height X
      (show 1 ≤ positiveHeight X by omega) le_rfl
    by_contra hn
    have hgrade : ℓ-1 ≤ k*positiveHeight X := by omega
    have hw : (k : ℝ)*X.d ≤ 1-2*(X.d-X.bottomMass) := by nlinarith
    have hz := repeated_prefix_mass_zero X hconductor (height_le X) hgrade hw
    rw [hz] at hp
    exact lt_irrefl 0 hp

end Shortcut.W8EX.CoreJia.DensePositivePrefix

