module
-- W8EX port: verbatim copy of `CoreJia.PositiveTopSmallComplete` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.PositiveTopHoles
public import Shortcut.W8EX.Port.HalfHoleNumerics
public import Shortcut.W8EX.Port.StairHalfHole
public import Shortcut.W8EX.Port.CommonPhaseRank
public import Shortcut.W8EX.Port.DenseSmallComplete

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! P05 on the exact original model. Continuous multi-source growth,
the actual safe ideal, finite half-hole comparison and the original stair
pay the entire closed positive-TOP small window. All label restrictions
and all normalizing factors are transported by the original model API. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.PositiveTopSmallComplete
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open RealFiniteGrowth PositiveTopHoles HalfHoleNumerics SmallHoleBudget
open MiddlePrefix DenseWordBudget HalfSupport ModelRestriction

variable {q ℓ : ℕ} [NeZero q]

/-- Complete actual half-hole payment. The safe ideal may be nonclosed:
a strict failure would already be witnessed by one compact actual subset. -/
theorem actual_half_hole (X : Model q ℓ) (ht : 0<X.w8ex_safeMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤)
    {w : ℝ} (htw : X.w8ex_safeMass≤w) (hwd : w≤X.d/2)
    (hhalf : ∀ n : ℕ,finiteHoleSum X.d w n≤1/2) :
    X.bottomMass+X.w8ex_safeMass≤2*w := by
  by_contra hn
  have hfail : 2*w<X.bottomMass+X.w8ex_safeMass := lt_of_not_ge hn
  obtain ⟨A,hAc,hA,hpos,hle,hlarge⟩ := compact_safe_witness X ht hfail
  have hAb : ∀ g,A g⊆Icc 0 X.d := fun g t ht => (hA g ht).2
  have hpos' : 0<prefixMass A X.d := by rwa [← mass_eq_prefix A hAb]
  obtain ⟨g,t,hAt,_⟩ := FinitePrefix.actual_point_of_prefix_pos A hpos'
  have hw : 0≤w := ht.le.trans htw
  have he : 0<X.bottomMass := by linarith
  obtain ⟨N,hbudget⟩ := compact_safe_budget X he hgen A hAc hA ⟨g,t,hAt⟩
  have hstrict := finite_hh_strict (prefixMass_le (X.layers 0) X.positive.le)
    (hle.trans htw) hw hwd hlarge hhalf N N
  exact not_lt_of_ge hbudget hstrict

/-- The original common-phase middle frame keeps both endpoint masses.
The safe ideal dominates the actual TOP, so its paid endpoint budget
immediately pays the unchanged full original score. -/
theorem score_le_of_endpoint_budget (X : Model q ℓ) {w : ℝ}
    (hu : X.ordinary≤w) (hbudget : X.bottomMass+X.w8ex_safeMass≤2*w) :
    X.score X.d≤w := by
  have hf := middle_layer_frame X
  have ht := topMass_le_safeMass X
  have hℓ : (0:ℝ)<ℓ := by exact_mod_cast (show 0<ℓ by have := X.large; omega)
  have hcoef : 0≤(ℓ:ℝ)-2 := by
    have hh : (2:ℝ)≤ℓ := by exact_mod_cast (show 2≤ℓ by have := X.large; omega)
    linarith
  have hp := mul_le_mul_of_nonneg_left hu hcoef
  have hs : (ℓ:ℝ)*X.score X.d≤(ℓ:ℝ)*w := by nlinarith
  exact (mul_le_mul_iff_right₀ hℓ).mp hs

/-- Payment with all actual bottom-prefix labels generating the original
group. The dense exit handles the half-density boundary; all remaining
HH hypotheses are then proved from the same original score data. -/
theorem paid_generated_positive (X : Model q ℓ) (htop : 0<X.topMass)
    (hwindow : X.d≤1/((ℓ-2:ℕ):ℝ))
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤) : X.Paid := by
  have hell : 3≤ℓ := by have := X.large; omega
  have hm : (3:ℝ)≤((ℓ-2:ℕ):ℝ) := by exact_mod_cast (show 3≤ℓ-2 by have := X.large; omega)
  have hthird : X.d≤1/3 := hwindow.trans (one_div_le_one_div_of_le (by norm_num) hm)
  by_cases hdense : X.d/2≤X.bottomMass
  · exact DenseSmallComplete.denseSmall q ℓ X hthird hdense
  · have hsparse : X.bottomMass≤X.d/2 := (lt_of_not_ge hdense).le
    let w : ℝ := max (stair ℓ X.d) X.ordinary
    have hu : X.ordinary≤w := le_max_right _ _
    have ht : 0<X.w8ex_safeMass := safeMass_pos_of_topMass_pos X htop
    have htw : X.w8ex_safeMass≤w := (safeMass_le_ordinary X).trans hu
    have hbudget : X.bottomMass+X.w8ex_safeMass≤2*w := by
      by_cases he : X.bottomMass≤w
      · linarith
      · have hwd : w≤X.d/2 := (lt_of_not_ge he).le.trans hsparse
        apply actual_half_hole X ht hgen htw hwd
        exact StairHalfHole.half_hole_of_stair_le hell X.positive.le hwindow (le_max_left _ _)
    exact score_le_of_endpoint_budget X hu hbudget

/-- Exact original-model payment. Restriction is to the subgroup generated
by every actual scoring-prefix label, with the same original target and
the proven ratio of original finite-label denominators. -/
theorem paid_positive_top_small (X : Model q ℓ) (htop : 0<X.topMass)
    (hwindow : X.d≤1/((ℓ-2:ℕ):ℝ)) : X.Paid := by
  classical
  let H := AddSubgroup.closure (prefixLabels X)
  by_cases hη : X.eta∈H
  · let Y := restrict X H hη
    have hsupport : prefixLabels X⊆H := AddSubgroup.subset_closure
    have htopY : 0<Y.topMass := by
      have he := restrict_layer_mass X H hη hsupport (i:=ℓ-1) le_rfl
      change X.topMass=ratio H*Y.topMass at he
      have hr := ratio_pos H
      nlinarith
    have hgen : AddSubgroup.closure {g | (prefixSource Y 0 g).Nonempty}=⊤ :=
      restricted_prefix_generates X hη
    exact paid_of_restrict X H hη hsupport (paid_generated_positive Y htopY hwindow hgen)
  · exact paid_of_target_outside_generated_support X hη


end Shortcut.W8EX.CoreJia.PositiveTopSmallComplete

