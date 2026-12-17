module
-- W8EX port: verbatim copy of `CoreJia.DenseWindowPayment` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseWindowFrames
public import Shortcut.W8EX.Port.DenseFixedLow
public import Shortcut.W8EX.Port.DenseQuarterNumerics
public import Shortcut.W8EX.Port.DenseThirdBounds

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Complete payments in the two upper dense windows for general large
layer counts. All continuous bounds and ordinary menus are already proved
on the original finite group; no bound is supplied as a new premise. -/
noncomputable section
open Set
namespace Shortcut.W8EX.CoreJia.DenseWindowPayment
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open SmallHoleBudget TriangleBounds DenseFixedLow DenseWindowFrames
open OrdinaryBands DenseQuarterNumerics DenseThirdBounds

theorem small_hole_quarter_endpoint {m d : ℝ} (hm : 18 ≤ m)
    (hd : 1/5 ≤ d) (hd4 : d ≤ 1/4) (n : ℕ) :
    d-(1-3*d)/4+finiteHoleSum d ((1-2*((1-3*d)/4))/m) n ≤
      (m+1)*max (1/30) (d-1/5) := by
  have hm0 : 0 < m := by linarith
  have hT : 0 < (1+3*d)/2 := by linarith
  have hs := scaled_triangle_bound (d := d) hT hm0 n
  have hc := smooth_numerator_bound hm hd hd4
  have he₁ : 1-2*((1-3*d)/4)=(1+3*d)/2 := by ring
  have he₂ : m*d^2/(2*((1+3*d)/2))=m*d^2/(1+3*d) := by
    congr 1
    ring
  have he₃ : ((1+3*d)/2)/(8*m)=(1+3*d)/(16*m) := by field_simp; ring
  rw [he₁]
  rw [he₂,he₃] at hs
  linarith

variable {q ℓ : ℕ} [NeZero q]

theorem paid_of_scaled_bound (X : Model q ℓ)
    (h : (ℓ : ℝ)*X.score X.d ≤ (ℓ : ℝ)*X.bound) : X.Paid := by
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by have := X.large; omega)
  change X.score X.d ≤ X.bound
  nlinarith only [h,hp]

theorem frame_stair_le_scaled_bound (X : Model q ℓ) :
    X.d+finiteHoleSum X.d (1/((ℓ-1 : ℕ) : ℝ)) (ℓ-2) ≤ (ℓ : ℝ)*X.bound := by
  have hn : ℓ-1-1=ℓ-2 := by omega
  have hstair := stair_numerator (show 2 ≤ ℓ by have := X.large; omega) X.positive.le
  dsimp only [frameTriangle] at hstair
  rw [hn] at hstair
  rw [← hstair]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)

theorem ordinary_menu_quarter (X : Model q ℓ)
    (hd : 1/5 ≤ X.d) (hd4 : X.d ≤ 1/4) :
    max (1/30 : ℝ) (X.d-1/5) ≤ X.ordinary :=
  max_le (lower_thirtieth X.eta hd) (lower_fifth_offset X.eta hd hd4)

theorem paid_quarter (X : Model q ℓ) (hℓ : 19 ≤ ℓ)
    (hlower : 1 / 5 ≤ X.d) (hupper : X.d ≤ 1 / 4)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) : X.Paid := by
  have hm : (18 : ℝ) ≤ ((ℓ-1 : ℕ) : ℝ) := by exact_mod_cast (show 18 ≤ ℓ-1 by omega)
  have hm0 : (0 : ℝ) < ((ℓ-1 : ℕ) : ℝ) := by linarith
  have hcast : ((ℓ-1 : ℕ) : ℝ)+1=(ℓ : ℝ) := by exact_mod_cast (show ℓ-1+1=ℓ by omega)
  have hmenu : (((ℓ-1 : ℕ) : ℝ)+1)*max (1/30 : ℝ) (X.d-1/5) ≤
      (ℓ : ℝ)*X.bound := by
    rw [hcast]
    exact mul_le_mul_of_nonneg_left
      ((ordinary_menu_quarter X hlower hupper).trans (le_max_right _ _)) (Nat.cast_nonneg _)
  apply paid_of_scaled_bound X
  by_cases hlarge : (1-3*X.d)/4 ≤ X.d-X.bottomMass
  · exact (large_hole_quarter_frame X hm hlower hupper hdense hconductor hlarge).trans
      ((linear_numerator_bound hm).trans hmenu)
  · have ht : 0 < (1-3*X.d)/4 := by linarith
    have hx : 0 ≤ X.d-X.bottomMass :=
      sub_nonneg.mpr (prefixMass_le _ X.positive.le)
    have hxt : X.d-X.bottomMass ≤ (1-3*X.d)/4 := le_of_lt (lt_of_not_ge hlarge)
    have hframe := birth_triangle X hdense hconductor
    have hend := affine_frame_endpoints (d := X.d) (c := 2) hm0 ht hx hxt (ℓ-2)
    apply (hframe.trans hend).trans
    apply max_le (frame_stair_le_scaled_bound X)
    exact (small_hole_quarter_endpoint hm hlower hupper (ℓ-2)).trans hmenu

theorem paid_third (X : Model q ℓ) (hℓ : 17 ≤ ℓ)
    (hlower : 1 / 4 ≤ X.d) (hupper : X.d ≤ 1 / 3)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) : X.Paid := by
  have hm : (16 : ℝ) ≤ ((ℓ-1 : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ ℓ-1 by omega)
  have hm0 : (0 : ℝ) < ((ℓ-1 : ℕ) : ℝ) := by linarith
  have hcast : ((ℓ-1 : ℕ) : ℝ)+1=(ℓ : ℝ) := by exact_mod_cast (show ℓ-1+1=ℓ by omega)
  apply paid_of_scaled_bound X
  by_cases hlarge : (1-2*X.d)/3 ≤ X.d-X.bottomMass
  · have hmenu : (((ℓ-1 : ℕ) : ℝ)+1)*max (1/20 : ℝ) (X.d-1/4) ≤
        (ℓ : ℝ)*X.bound := by
      rw [hcast]
      exact mul_le_mul_of_nonneg_left
        ((ordinary_menu_third X.eta hlower hupper).trans (le_max_right _ _)) (Nat.cast_nonneg _)
    exact (large_hole_third_frame X hm hlower hupper hdense hconductor hlarge).trans
      ((large_hole_third hm).trans hmenu)
  · have ht : 0 < (1-2*X.d)/3 := by linarith
    have hx : 0 ≤ X.d-X.bottomMass :=
      sub_nonneg.mpr (prefixMass_le _ X.positive.le)
    have hxt : X.d-X.bottomMass ≤ (1-2*X.d)/3 := le_of_lt (lt_of_not_ge hlarge)
    have hframe := improved_triangle X hlower hupper hdense hconductor
    have hend := affine_frame_endpoints (d := X.d) (c := 1) hm0 ht hx hxt (ℓ-2)
    simp only [one_mul] at hend
    apply (hframe.trans hend).trans
    apply max_le (frame_stair_le_scaled_bound X)
    apply (small_hole_third_endpoint hm hlower hupper (ℓ-2)).trans
    rw [hcast]
    exact mul_le_mul_of_nonneg_left
      ((ordinary_lower_third X.eta hlower hupper).trans (le_max_right _ _)) (Nat.cast_nonneg _)

end Shortcut.W8EX.CoreJia.DenseWindowPayment

