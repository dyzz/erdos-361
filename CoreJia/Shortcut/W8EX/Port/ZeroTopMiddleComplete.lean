module
-- W8EX port: verbatim copy of `SevenFringePayment.lean` lines 466-562 (section `CoreJia.ZeroTopMiddleComplete`,
-- port436), namespace renamed. The rest of SevenFringePayment (ℓ = 7 root material, heavy imports) is not needed.
public import Shortcut.W8EX.Port.MiddleMixedPair
public import Shortcut.W8EX.Port.SparsePairPayment
public import Shortcut.W8EX.Port.ClosedLayerCap
public import Shortcut.W8EX.Port.CommonPhaseRank
public import Shortcut.W8EX.Port.DenseSmallComplete

@[expose] public section

namespace CoreJia
end CoreJia

/-! P03 on the exact original model and closed quarter-to-third window.
Actual support restriction, dense payment, sparse mixed growth, the common
ordinary rank frame, and finite complementary-layer payment are all proved.
The public root has no paper or geometric hypothesis beyond the contract. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.ZeroTopMiddleComplete
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open DenseWordBudget DensePositivePrefix MiddlePrefix MiddleMixedPair
open HalfSupport ModelRestriction PrefixPrice

variable {q ℓ : ℕ} [NeZero q]

/-- Exact ordinary payment for the sparse generated-support branch.
Zero TOP mass is used only in the score/head bookkeeping; no TOP atom is
deleted or replaced by an emptiness assumption. -/
theorem ordinary_of_generated_sparse (X : Model q ℓ)
    (htop : X.topMass=0) (hlower : 1/4 ≤ X.d) (hupper : X.d ≤ 1/3)
    (hsparse : X.bottomMass ≤ X.d/2)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤) :
    X.score X.d ≤ X.ordinary := by
  have hscale : (0 : ℝ) < ℓ := by
    exact_mod_cast (show 0 < ℓ by have := X.large; omega)
  by_cases hsmall : X.bottomMass ≤ 2*X.ordinary
  · have hf := middle_layer_frame X
    rw [htop] at hf
    have hs : (ℓ : ℝ)*X.score X.d ≤ (ℓ : ℝ)*X.ordinary := by linarith
    exact (mul_le_mul_iff_right₀ hscale).mp hs
  · have hhard : 2*X.ordinary < X.bottomMass := lt_of_not_ge hsmall
    have hguards := ordinary_guards X hlower hupper
    have hu : 0 ≤ X.ordinary :=
      le_csSup (ordinaryValues_bdd X.eta X.positive.le) (Or.inl rfl)
    have hehi : X.bottomMass ≤ 3*X.ordinary := by linarith [hguards.1]
    have hJ : positiveHeight X < ℓ-1 := by
      by_contra hn
      have hJm : positiveHeight X=ℓ-1 := by have := height_le X; omega
      have hp := positive_below_height X
        (show 1 ≤ positiveHeight X by have := X.large; omega) le_rfl
      rw [hJm] at hp
      change 0 < X.topMass at hp
      rw [htop] at hp
      exact lt_irrefl 0 hp
    obtain ⟨h,hh⟩ := X.prime.odd_of_ne_two (by have := X.large; omega)
    have hm : ℓ-1=2*h := by omega
    have hh3 : 3 ≤ h := by have := X.large; omega
    have hpay := SparsePairPayment.quarter_third_payment
      (fun j => prefixMass (X.layers j) X.d) hm hh3 hJ hu hhard.le hehi
      (by
        intro j _ hjJ
        exact layer_mass_antitone X (Nat.zero_le _) (hjJ.trans (height_le X)))
      (by
        intro j _ hjJ hgrade
        exact ClosedLayerCap.four_letter_cap X hupper (hjJ.trans (height_le X)) hgrade)
      (by
        intro j hj hjJ hcomp
        have hc := complementary_pair X hlower hupper hsparse hhard hgen
          (i:=j) (j:=ℓ-1-j) (hjJ.trans (height_le X)) (by omega) (by omega)
          (positive_below_height X hj hjJ)
          (positive_below_height X (by omega) hcomp)
        linarith [hguards.1])
    have hlen : ℓ-1+1=ℓ := by have := X.large; omega
    rw [hlen,← score_eq_height X] at hpay
    exact (mul_le_mul_iff_right₀ hscale).mp hpay

/-- Full original-model payment. Restriction changes only the label
presentation and its exact normalization; the original score and ordinary
supremum are transported by the already proved restriction equivalences. -/
theorem paid_zero_top_middle (X : Model q ℓ)
    (htop : X.topMass=0) (hlower : 1/4 ≤ X.d) (hupper : X.d ≤ 1/3) : X.Paid := by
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
    apply paid_of_restrict X H hη hsupport
    by_cases hdense : Y.d/2 ≤ Y.bottomMass
    · exact DenseSmallComplete.denseSmall (Nat.card H) ℓ Y hupper hdense
    · have hsparse : Y.bottomMass ≤ Y.d/2 := (lt_of_not_ge hdense).le
      have hu := ordinary_of_generated_sparse Y htopY hlower hupper hsparse hgen
      exact hu.trans (le_max_right _ _)
  · exact paid_of_target_outside_generated_support X hη


end Shortcut.W8EX.CoreJia.ZeroTopMiddleComplete
