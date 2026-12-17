module
-- W8EX port: verbatim copy of `CoreJia.ZeroTopSmallComplete` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.SmallHingeConsumer
public import Shortcut.W8EX.Port.SmallHingeIteration
public import CoreJia.MultiSourceGrowth
public import Shortcut.W8EX.Port.DenseSmallComplete

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! P01 on the exact original model and closed smallest window.
The actual prefix-generated subgroup is retained, including its zero-time
and cutoff atoms. Repeated-source growth gives every natural mesh defect;
the ordinary reciprocal prices, BMAX and a closed conductor then pay the
sparse hard branch. No paper or growth premise remains in the public root. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.ZeroTopSmallComplete
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open DenseWordBudget MiddlePrefix HalfSupport ModelRestriction
open SmallHingeIteration SmallHingeConsumer

variable {q ℓ : ℕ} [NeZero q]

/-- The actual repeated-source H1 theorem supplies the complete mesh
hinge on the original bottom layer. The positive attained endpoint comes
from compactness and the sparse reflection bound, not from a new premise. -/
theorem actual_mesh_hinge (X : Model q ℓ)
    (hsparse : X.bottomMass ≤ X.d/2) (hpos : 0 < X.bottomMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ,
      (n : ℝ)*ρ-prefixMass (X.layers 0) ((n : ℝ)*ρ) ≤
        SmallHoleBudget.finiteHoleSum X.d X.bottomMass n := by
  obtain ⟨ρ,σ,hρ0,hρd,hend,hmax⟩ := prefix_maximum X
  have hdouble := double_mass_le_maximum X hsparse hρ0 hmax
  have hρ : 0 < ρ := by linarith
  refine ⟨ρ,hρ,?_⟩
  intro n
  apply mesh_hole_bound_of_increment X hρd hmax ?_ n
  intro k _
  have hh := MultiSourceGrowth.repeated_increment hρ (prefixSource X 0)
    (prefix_compact X (Nat.zero_le _)) hmax (prefix_origin X) hend hgen k
  have hmass : RealFiniteGrowth.mass (prefixSource X 0)=X.bottomMass := rfl
  rw [hmass] at hh
  simpa only [repeatFamily] using hh

/-- The generated-support model is paid in all density and ordinary-frame
branches. The hard branch consumes the proved actual hinge, not a paper input. -/
theorem paid_generated_small (X : Model q ℓ)
    (htop : X.topMass=0) (hsmall : X.d ≤ 1/((ℓ-1:ℕ) : ℝ))
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤) : X.Paid := by
  by_cases hdense : X.d/2 ≤ X.bottomMass
  · have hm : (3 : ℝ) ≤ ((ℓ-1:ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ ℓ-1 by have := X.large; omega)
    have hthird : X.d ≤ 1/3 :=
      hsmall.trans (one_div_le_one_div_of_le (by norm_num) hm)
    exact DenseSmallComplete.denseSmall q ℓ X hthird hdense
  · have hsparse : X.bottomMass ≤ X.d/2 := (lt_of_not_ge hdense).le
    by_cases hframe : X.bottomMass ≤ 2*X.ordinary
    · exact LowLayerOrdinary.paid_of_small_zero_top_frame X hsmall htop hframe
    · have hhard : 2*X.ordinary < X.bottomMass := lt_of_not_ge hframe
      have hu : 0 ≤ X.ordinary :=
        le_csSup (ordinaryValues_bdd X.eta X.positive.le) (Or.inl rfl)
      have hpos : 0 < X.bottomMass := by linarith
      obtain ⟨ρ,hρ,hmesh⟩ := actual_mesh_hinge X hsparse hpos hgen
      exact paid_sparse_of_mesh_hinge X hsmall hsparse hhard.le hρ hmesh

/-- Complete payment on the unchanged original cyclic model. Restriction
uses every actual bottom-prefix label and transports the exact original
score and ordinary supremum with their original normalization. -/
theorem paid_zero_top_small (X : Model q ℓ)
    (htop : X.topMass=0) (hsmall : X.d ≤ 1/((ℓ-1:ℕ) : ℝ)) : X.Paid := by
  classical
  let H := AddSubgroup.closure (prefixLabels X)
  by_cases hη : X.eta ∈ H
  · let Y := restrict X H hη
    have hsupport : prefixLabels X ⊆ H := AddSubgroup.subset_closure
    have htopY : Y.topMass=0 := by
      have he := restrict_layer_mass X H hη hsupport (i:=ℓ-1) le_rfl
      change X.topMass=ratio H*Y.topMass at he
      rw [htop] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (ratio_pos H).ne'
    have hgen : AddSubgroup.closure {g | (prefixSource Y 0 g).Nonempty}=⊤ :=
      restricted_prefix_generates X hη
    exact paid_of_restrict X H hη hsupport (paid_generated_small Y htopY hsmall hgen)
  · exact paid_of_target_outside_generated_support X hη


end Shortcut.W8EX.CoreJia.ZeroTopSmallComplete

