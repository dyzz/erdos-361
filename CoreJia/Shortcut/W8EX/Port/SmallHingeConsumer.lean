module
-- W8EX port: verbatim copy of `CoreJia.SmallHingeConsumer` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.MiddleMixedPair
public import Shortcut.W8EX.Port.TotalHoleConductor
public import Shortcut.W8EX.Port.SmallHoleBudget
public import Shortcut.W8EX.Port.DenseInitialBands
public import Shortcut.W8EX.Port.LowLayerOrdinary

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Complete P01 consumer after the explicit actual prefix-growth hinge.
All ordinary prices, the unbounded natural BMAX estimate, the closed
conductor, physical third-layer emptiness and final score are proved here.
This reusable consumer keeps its mesh growth premise explicit. The actual
H1 theorem is installed in ZeroTopSmallComplete to discharge that premise. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.SmallHingeConsumer
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open SmallHoleBudget DensePositivePrefix MiddleMixedPair

variable {q ℓ : ℕ} [NeZero q]

/-- The exact reciprocal price at some natural index at least six.
The index is unbounded. Both entries come from actual ordinary bands on
the original label group and target, with closed reciprocal endpoints. -/
theorem reciprocal_price_data (X : Model q ℓ) (hwindow : X.d ≤ 1/5) :
    ∃ N : ℕ, 6 ≤ N ∧ 1/((N : ℝ)*((N : ℝ)+1)) ≤ X.ordinary ∧
      X.d-1/(N : ℝ) ≤ X.ordinary := by
  obtain ⟨r,hr,hlo,hhi⟩ := DenseInitialBands.reciprocal_window X.positive hwindow
  have hconst := OrdinaryBands.lower_reciprocal_band X.eta (r+1) (by omega)
    (show 1/((r+1:ℕ) : ℝ) ≤ X.d by simpa using hlo)
  have hoff := OrdinaryBands.band_lower X.eta r (by omega)
    (a:=1/((r : ℝ)+1)) (b:=X.d) le_rfl hlo hhi le_rfl
  refine ⟨r+1,by omega,hconst,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one,Model.ordinary] using hoff

/-- BMAX on every finite truncation, without a reciprocal-index cutoff. -/
theorem finite_holes_le (X : Model q ℓ) (hwindow : X.d ≤ 1/5)
    (hprice : 2*X.ordinary ≤ X.bottomMass) (n : ℕ) :
    finiteHoleSum X.d X.bottomMass n ≤ 2/7 := by
  obtain ⟨N,hN,hconst,hoff⟩ := reciprocal_price_data X hwindow
  apply finite_hole_bound hN
  · calc
      2/((N : ℝ)*((N : ℝ)+1)) = 2*(1/((N : ℝ)*((N : ℝ)+1))) := by ring
      _ ≤ 2*X.ordinary := mul_le_mul_of_nonneg_left hconst (by norm_num)
      _ ≤ X.bottomMass := hprice
  · exact (mul_le_mul_of_nonneg_left hoff (by norm_num : (0 : ℝ) ≤ 2)).trans hprice

/-- The displayed actual mesh growth inequality implies the full closed
conductor through BMAX, including every finite natural truncation. -/
theorem ray_of_mesh_hinge (X : Model q ℓ) (hwindow : X.d ≤ 1/5)
    (hprice : 2*X.ordinary ≤ X.bottomMass) {ρ : ℝ} (hρ : 0 < ρ)
    (hmesh : ∀ n : ℕ, (n : ℝ)*ρ-prefixMass (X.layers 0) ((n : ℝ)*ρ) ≤
      finiteHoleSum X.d X.bottomMass n) :
    ∀ g, Ici (4/7 : ℝ) ⊆ X.layers 0 g := by
  have hh := TotalHoleConductor.closed_ray_of_mesh_hole_bound (X.layers 0)
    (fun g => X.valid.closed 0 (Nat.zero_le _) g)
    (by
      intro g h s t hs ht
      simpa using X.valid.additive 0 0 (Nat.zero_le _) (Nat.zero_le _) g h s t hs ht)
    (G:=(2/7 : ℝ)) hρ (fun n => (hmesh n).trans (finite_holes_le X hwindow hprice n))
  norm_num only [show (2 : ℝ)*(2/7)=4/7 by ring] at hh
  exact hh

/-- A full ray from 4/7 forces actual emptiness of the third scoring
layer. The integer bound holds for every m≥6, so no prime congruence or
discarding of a boundary atom is needed. -/
theorem third_prefix_empty (X : Model q ℓ)
    (hsmall : X.d ≤ 1/((ℓ-1:ℕ) : ℝ))
    (hray : ∀ g, Ici (4/7 : ℝ) ⊆ X.layers 0 g) :
    ∀ g, X.layers 3 g ∩ Icc 0 X.d=∅ := by
  let m : ℕ := ℓ-1
  let r : ℕ := (m+2)/3
  have hm : 6 ≤ m := by dsimp only [m]; have := X.large; omega
  have hgrade : ℓ-1 ≤ r*3 := by dsimp only [r,m]; omega
  have hratio : 7*r ≤ 3*m := by dsimp only [r]; omega
  have hratioR : (7 : ℝ)*(r : ℝ) ≤ 3*(m : ℝ) := by exact_mod_cast hratio
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmd : (m : ℝ)*X.d ≤ 1 := by
    have hh := (le_div_iff₀ hmpos).mp hsmall
    nlinarith only [hh]
  have htime : (r : ℝ)*X.d ≤ 3/7 := by
    have hh := mul_le_mul_of_nonneg_right hratioR X.positive.le
    nlinarith only [hh,hmd]
  apply prefix_empty_of_top_empty X (i:=3) (k:=r)
    (by have := X.large; omega) hgrade (T:=(3/7 : ℝ)) ?_ htime
  intro g t _ ht htD
  have hh := top_time_gt_of_ray X hray htD
  linarith

/-- The unchanged original score is paid by its original stair after the
physical third-layer empty-prefix conclusion. TOP mass is not an input. -/
theorem paid_sparse_of_ray (X : Model q ℓ)
    (hsmall : X.d ≤ 1/((ℓ-1:ℕ) : ℝ))
    (hsparse : X.bottomMass ≤ X.d/2) (hprice : 2*X.ordinary ≤ X.bottomMass)
    (hray : ∀ g, Ici (4/7 : ℝ) ⊆ X.layers 0 g) : X.Paid := by
  have he := third_prefix_empty X hsmall hray
  have hz3 : prefixMass (X.layers 3) X.d=0 := by
    simp [prefixMass,intervalMass,he]
  have hz : ∀ i, 3 ≤ i → i < ℓ → prefixMass (X.layers i) X.d=0 := by
    intro i hi hiℓ
    apply le_antisymm _ (prefixMass_nonneg _ _)
    exact (layer_mass_antitone X hi (by omega)).trans hz3.le
  have h1 := LowLayerOrdinary.small_window_layer_bound X hsmall
    (i:=1) (by omega) (by have := X.large; omega)
  have h2 := LowLayerOrdinary.small_window_layer_bound X hsmall
    (i:=2) (by omega) (by have := X.large; omega)
  exact paid_of_two_low_layers X hsmall hz h1 h2 (by linarith)

/-- Sparse P01 consumer with the actual mesh-growth inequality stated
explicitly for composition with the proved repeated-source H1 theorem. -/
theorem paid_sparse_of_mesh_hinge (X : Model q ℓ)
    (hsmall : X.d ≤ 1/((ℓ-1:ℕ) : ℝ))
    (hsparse : X.bottomMass ≤ X.d/2) (hprice : 2*X.ordinary ≤ X.bottomMass)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hmesh : ∀ n : ℕ, (n : ℝ)*ρ-prefixMass (X.layers 0) ((n : ℝ)*ρ) ≤
      finiteHoleSum X.d X.bottomMass n) : X.Paid := by
  have hm : (5 : ℝ) ≤ ((ℓ-1:ℕ) : ℝ) := by
    exact_mod_cast (show 5 ≤ ℓ-1 by have := X.large; omega)
  have hd : X.d ≤ 1/5 := hsmall.trans (one_div_le_one_div_of_le (by norm_num) hm)
  exact paid_sparse_of_ray X hsmall hsparse hprice (ray_of_mesh_hinge X hd hprice hρ hmesh)

end Shortcut.W8EX.CoreJia.SmallHingeConsumer

