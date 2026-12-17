module
-- W8EX port: verbatim copy of `CoreJia.SafeIdealOrdinary` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.ReturnIdeal
public import Shortcut.W8EX.Port.PositiveCompactCompletion
public import Shortcut.W8EX.Port.CompactPrefix

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! The actual safe ideal pays its own mass at the same ordinary supremum.

The auxiliary ordinary objects are built from compact positive subsets. The
original J, its atoms, and the original layered object are never modified.
-/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

variable {q ℓ : ℕ} [NeZero q] (X : Model q ℓ)

/-- A positive compact source whose actual words omit the original target has
an ordinary completion in the same group, target and scoring cutoff. -/
theorem compact_word_mass_le_ordinary {K : Set (ℝ × ZMod q)}
    (hcompact : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hpositive : ∀ p ∈ K, ε ≤ p.1)
    (hwords : ∀ n : ℕ,
      ((1 : ℝ), X.eta) ∉ PositiveCompactCompletion.words K n) :
    prefixMass (fun g => {t | (t, g) ∈ K}) X.d ≤ X.ordinary := by
  obtain ⟨C, hCc, hKC, hC0, hCn, hCa, hCz⟩ :=
    PositiveCompactCompletion.exists_closed_completion_of_words_avoid
      (z := ((1 : ℝ), X.eta)) hcompact hε hpositive (by norm_num) hwords
  let Ω : ZMod q → Set ℝ := fun g => {t | (t, g) ∈ C}
  have hΩ : TargetAdmissible Ω X.eta := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g t ht
      exact hCn (t, g) ht
    · intro g
      exact hCc.preimage (continuous_id.prodMk continuous_const)
    · exact hC0
    · intro g k s t hs ht
      exact hCa (s, g) hs (t, k) ht
    · exact hCz
  calc
    prefixMass (fun g => {t | (t, g) ∈ K}) X.d ≤ prefixMass Ω X.d :=
      prefixMass_subset (fun g t ht => hKC ht) X.d
    _ ≤ X.ordinary := le_csSup (ordinaryValues_bdd X.eta X.positive.le)
      (Or.inr ⟨Ω, hΩ, rfl⟩)

/-- The complete Borel source mass is bounded by the actual ordinary supremum
when every finite word is safe. Compact approximation retains the original
normalization and uses one common source across all labels. -/
theorem borel_word_mass_le_ordinary (A : ZMod q → Set ℝ)
    (hA : ∀ g, MeasurableSet (A g))
    (hwords : ∀ n : ℕ, ((1 : ℝ), X.eta) ∉
      PositiveCompactCompletion.words {p : ℝ × ZMod q | p.1 ∈ A p.2} n) :
    prefixMass A X.d ≤ X.ordinary := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K, a, hKc, ha, hKa, hKA, hKm⟩ :=
    CompactPrefix.exists_compact_positive_approx A hA X.d hε
  have hsub (n : ℕ) : PositiveCompactCompletion.words K n ⊆
      PositiveCompactCompletion.words {p : ℝ × ZMod q | p.1 ∈ A p.2} n := by
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n ih =>
      rintro p ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, (hKA u hu).1, v, ih hv, rfl⟩
  have hpay := compact_word_mass_le_ordinary X hKc ha hKa
    (fun n ht => hwords n (hsub n ht))
  exact hKm.trans (_root_.add_le_add hpay (le_rfl : ε ≤ ε))

theorem compact_safe_mass_le_ordinary {K : Set (ℝ × ZMod q)}
    (hcompact : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hpositive : ∀ p ∈ K, ε ≤ p.1)
    (hKJ : ∀ p ∈ K, p.1 ∈ X.w8ex_safeIdeal p.2) :
    prefixMass (fun g => {t | (t, g) ∈ K}) X.d ≤ X.ordinary := by
  let J : Set (ℝ × ZMod q) := {p | p.1 ∈ X.w8ex_safeIdeal p.2}
  have hJ : ∀ p ∈ J, ∀ r ∈ J, p + r ∈ J := by
    intro p hp r hr
    exact safeIdeal_add X hp hr
  apply compact_word_mass_le_ordinary X hcompact hε hpositive
  intro n ht
  rcases PositiveCompactCompletion.words_subset_zero_or (show K ⊆ J from fun p hp => hKJ p hp) hJ ht with hz | hz
  · have hfst := congrArg Prod.fst hz
    norm_num at hfst
  · exact target_not_mem_safeIdeal X hz

theorem exists_compact_safe_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ZMod q → Set ℝ,
      (∀ g, K g ⊆ X.w8ex_safeIdeal g ∩ Ioc 0 X.d) ∧ (∀ g, IsCompact (K g)) ∧
      X.w8ex_safeMass ≤ prefixMass K X.d + ε :=
  CompactPrefix.exists_fiber_compact_approx X.w8ex_safeIdeal (safeIdeal_measurable X) X.d hε

/-- J may be nonclosed. Nevertheless its entire original prefix mass is
bounded by the same actual ordinary supremum, by compact inner approximation. -/
theorem safeMass_le_ordinary : X.w8ex_safeMass ≤ X.ordinary := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K, a, hKc, ha, hKa, hKJ, hKm⟩ :=
    CompactPrefix.exists_compact_positive_approx X.w8ex_safeIdeal
      (safeIdeal_measurable X) X.d hε
  have hpay : prefixMass (fun g => {t | (t, g) ∈ K}) X.d ≤ X.ordinary :=
    compact_safe_mass_le_ordinary X hKc ha hKa (fun p hp => (hKJ p hp).1)
  exact hKm.trans (_root_.add_le_add hpay (le_rfl : ε ≤ ε))

end Shortcut.W8EX.CoreJia

