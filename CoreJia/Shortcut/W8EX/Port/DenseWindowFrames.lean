module
-- W8EX port: verbatim copy of `CoreJia.DenseWindowFrames` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DensePositivePrefix
public import Shortcut.W8EX.Port.DenseReflectedPrice
public import Shortcut.W8EX.Port.TriangleBounds

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Actual score frames for the two remaining dense windows. The exact
positive-mass head only rewrites a finite sum; no actual layer is changed. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DenseWindowFrames
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open DenseBirthPrice DensePositivePrefix DenseReflectedPrice DenseMassPrice
open PrefixPrice SmallHoleBudget TriangleBounds

variable {q ℓ : ℕ} [NeZero q]

theorem birth_triangle (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    (ℓ : ℝ)*X.score X.d ≤ X.d-(X.d-X.bottomMass)+
      finiteHoleSum X.d ((1-2*(X.d-X.bottomMass))/((ℓ-1 : ℕ) : ℝ)) (ℓ-2) := by
  have h := score_birth_bound_truncated X hdense hconductor
  apply h.trans_eq
  rw [sub_sub_cancel]
  congr 1
  unfold finiteHoleSum
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold birthBudget
  ring

/-- The complete actual head has a stronger common mass price in the
quarter-to-third window. Its finite triangle has the same original m. -/
theorem improved_triangle (X : Model q ℓ)
    (hlower : 1/4 ≤ X.d) (hupper : X.d ≤ 1/3)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    (ℓ : ℝ)*X.score X.d ≤ X.d-(X.d-X.bottomMass)+
      finiteHoleSum X.d ((1-(X.d-X.bottomMass))/((ℓ-1 : ℕ) : ℝ)) (ℓ-2) := by
  have hh := height_mul_lt X (k := 2) (by norm_num; linarith) hdense hconductor
  have hkn : positiveHeight X ≤ ℓ-2 := by have := X.large; omega
  have hprice := full_prefix_price X hdense hconductor hlower hupper
    (height_le X) (fun j hj hjk => positive_below_height X hj hjk)
  rw [prefix_beta] at hprice
  have he : (positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1)*budget X/
      (2*((ℓ-1 : ℕ) : ℝ)) =
      (positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1)*
        (budget X/((ℓ-1 : ℕ) : ℝ))/2 := by ring
  rw [he] at hprice
  have hp := partial_le_triangle X.d (budget X/((ℓ-1 : ℕ) : ℝ)) hkn
  have hs := score_eq_height X
  dsimp only [budget] at hp hprice
  linarith

/-- A repeated-pair price for the actual complete positive head. The
integer ceiling bounds are part of the proof, for arbitrary r. -/
theorem reflected_score (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {r : ℕ} (hr : 0 < r) (hwide : 1 ≤ 2*(r : ℝ)*X.d)
    (hwindow : ((r : ℝ)+1)*X.d ≤ 1)
    (hthreshold : (1-(r : ℝ)*X.d)/((r : ℝ)+1) ≤ X.d-X.bottomMass) :
    (ℓ : ℝ)*X.score X.d ≤ X.bottomMass+
      ((ℓ-1 : ℕ) : ℝ)*X.d/(r : ℝ)-
        ((ℓ-1 : ℕ) : ℝ)*(1-(X.d-X.bottomMass))/(2*(r : ℝ)^2) := by
  let h : ℕ := (ℓ-1)/r+1
  have hcapacity : r*(h-1) ≤ ℓ-1 := by
    dsimp only [h]
    simpa only [Nat.add_sub_cancel,Nat.mul_comm] using Nat.div_mul_le_self (ℓ-1) r
  have htop : ℓ-1 ≤ r*h := by
    dsimp only [h]
    exact (Nat.lt_mul_div_succ (ℓ-1) hr).le
  have hp := reflected_prefix_mass_bound_of_window X hdense hconductor hr
    (height_le X) hcapacity htop hwide hwindow hthreshold
    (fun j hj hjk => positive_below_height X hj hjk)
  have hs := score_eq_height X
  dsimp only [budget] at hp
  linarith

theorem large_hole_quarter_frame (X : Model q ℓ)
    (hm : 18 ≤ ((ℓ - 1 : ℕ) : ℝ))
    (hlower : 1 / 5 ≤ X.d) (hupper : X.d ≤ 1 / 4)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g)
    (hthreshold : (1 - 3 * X.d) / 4 ≤ X.d - X.bottomMass) :
    (ℓ : ℝ)*X.score X.d ≤
      X.d/2+((ℓ-1 : ℕ) : ℝ)*(13*X.d/36-1/18) := by
  have h := reflected_score X hdense hconductor (r := 3) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)
    (by convert hthreshold using 1; norm_num)
  norm_num only [Nat.cast_ofNat] at h
  have hp := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ X.d/2-(X.d-X.bottomMass) by linarith)
  nlinarith only [h,hp]

theorem large_hole_third_frame (X : Model q ℓ)
    (hm : 16 ≤ ((ℓ-1 : ℕ) : ℝ))
    (_hlower : 1/4 ≤ X.d) (hupper : X.d ≤ 1/3)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    (hthreshold : (1-2*X.d)/3 ≤ X.d-X.bottomMass) :
    (ℓ : ℝ)*X.score X.d ≤
      X.d/2+((ℓ-1 : ℕ) : ℝ)*(9*X.d/16-1/8) := by
  have h := reflected_score X hdense hconductor (r := 2) (by omega)
    (by norm_num; linarith) (by norm_num; linarith)
    (by convert hthreshold using 1; norm_num)
  norm_num only [Nat.cast_ofNat] at h
  have hp := mul_nonneg (show 0 ≤ ((ℓ-1 : ℕ) : ℝ)-8 by linarith)
    (show 0 ≤ X.d/2-(X.d-X.bottomMass) by linarith)
  nlinarith only [h,hp]

end Shortcut.W8EX.CoreJia.DenseWindowFrames

