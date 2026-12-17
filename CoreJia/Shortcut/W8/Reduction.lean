module
public import Shortcut.W8.UniquePrime
public import Shortcut.W8.Support

@[expose] public section


/-!
# Definition 8.46 (reduced models) and Proposition 8.47 (a counterexample yields a reduced one)

`Reduced X` is Definition 8.46 of the windows revision, with `η = 0` and `q = 1` allowed, **without** the clause
`d < 1/3`: Theorem 8.221 (upper window) may then also be stated for reduced models only
(`original_of_reduced_split`). The other two exits that Prop 8.47 uses — (E1) small cutoff and (E6) zero top
layer, Prop 8.45 — are hypotheses here (`SmallCutoffPaid`, `ZeroTopPaid`), stated exactly as the existing Lean
theorems `CoreJiaG6.paid_small` and `CoreJiaAllLayersStructuralExits.zero_top_paid`.

The consumer additionally receives the minimal-counterexample hypothesis `MinimalBelow q` (every model with
fewer labels is paid), as in the paper ("take the counterexample with the fewest labels").

Main results:
* `allPaid_of_reduced : SmallCutoffPaid → ZeroTopPaid → ReducedPaid → CoreJia.AllPaid`
* `original_of_reduced : … → Erdos361.Final.CoreJia` (= the statement of `CoreJiaLive.original`)
* `original_of_reduced_split`: the same with the reduced obligation split at `d = 1/3`.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Shortcut.W8
open CoreJia CoreJia.Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations

/-- (E1), Prop 8.45; statement of `CoreJiaG6.paid_small`. -/
def SmallCutoffPaid : Prop :=
  ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), X.d ≤ 1 / ((ℓ - 2 : ℕ) : ℝ) → X.Paid

/-- (E6), Prop 8.45; statement of `CoreJiaAllLayersStructuralExits.zero_top_paid`. -/
def ZeroTopPaid : Prop :=
  ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), X.topMass = 0 → X.Paid

variable {q ℓ : ℕ} [NeZero q]

/-- **Definition 8.46** (reduced model), without the clause `d < 1/3`. -/
structure Reduced (X : Model q ℓ) : Prop where
  /-- `1/(ℓ-2) < d` -/
  cutoff_gt : 1 / ((ℓ - 2 : ℕ) : ℝ) < X.d
  /-- every prime `p ∣ q` has `p < ℓ` and `p ∣ η` -/
  primes : ∀ p : ℕ, p.Prime → p ∣ q → p < ℓ ∧ p ∣ X.eta.val
  /-- time zero occurs only in the bottom layer at label `0` -/
  zero_time : ∀ i g, (0 : ℝ) ∈ X.layers i g → i = 0 ∧ g = 0
  /-- first clock `(a, ρ)`: the least positive bottom time, `0 < a ≤ d` -/
  clock : ∃ a : ℝ, ∃ ρ : ZMod q, 0 < a ∧ a ≤ X.d ∧ a ∈ X.layers 0 ρ ∧
    ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t
  /-- the top layer has positive mass on `[0, d]` -/
  top_pos : 0 < X.topMass
  /-- the labels with positive bottom mass on `[0, d]` generate `ℤ/q` -/
  generates : AddSubgroup.closure (massLabels X) = ⊤

/-- The obligation left to the window blocks (8.7–8.11 and 8.221). -/
def ReducedPaid : Prop :=
  ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), Reduced X → MinimalBelow q → X.Paid

/-! ### The ε-truncation (Prop 8.47) -/

/-- Keep the points of time `≥ ε` in every layer, then put the origin back at bottom label `0`. -/
def truncLayers (X : Model q ℓ) (ε : ℝ) (i : ℕ) (g : ZMod q) : Set ℝ :=
  (X.layers i g ∩ Ici ε) ∪ {t | i = 0 ∧ g = 0 ∧ t = 0}

theorem truncLayers_layered (X : Model q ℓ) {ε : ℝ} (hε : 0 < ε) :
    Layered (ℓ - 1) X.eta (truncLayers X ε) := by
  have hv := X.valid
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i hi g t (⟨ht, -⟩ | ⟨-, -, rfl⟩)
    · exact hv.nonnegative i hi g t ht
    · exact le_rfl
  · intro i hi g
    refine (IsClosed.inter (hv.closed i hi g) isClosed_Ici).union ?_
    by_cases h : i = 0 ∧ g = 0
    · simp only [h.1, h.2, true_and]
      exact isClosed_singleton
    · have : {t : ℝ | i = 0 ∧ g = 0 ∧ t = 0} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h' => h ⟨h'.1, h'.2.1⟩
      rw [this]
      exact isClosed_empty
  · rintro i j hij hj g t (⟨ht, hte⟩ | ⟨rfl, rfl, rfl⟩)
    · exact Or.inl ⟨hv.nested i j hij hj g ht, hte⟩
    · exact Or.inr ⟨Nat.le_zero.mp hij, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · rintro i j hi hj g h s t (⟨hs, hse⟩ | ⟨rfl, rfl, rfl⟩) (⟨ht, hte⟩ | ⟨rfl, rfl, rfl⟩)
    · refine Or.inl ⟨hv.additive i j hi hj g h s t hs ht, ?_⟩
      have := hv.nonnegative j hj h t ht
      simp only [mem_Ici] at *
      linarith
    · simp only [add_zero]; rw [min_eq_left hi]
      exact Or.inl ⟨hs, hse⟩
    · simp only [zero_add]; rw [min_eq_left hj]
      exact Or.inl ⟨ht, hte⟩
    · exact Or.inr ⟨by simp, by simp, by simp⟩
  · rintro (⟨h1, -⟩ | ⟨-, -, h1⟩)
    · exact hv.avoids h1
    · exact one_ne_zero h1

/-- The truncated model `X'` (same `q, ℓ, η, d`). -/
def truncModel (X : Model q ℓ) {ε : ℝ} (hε : 0 < ε) : Model q ℓ :=
  { X with layers := truncLayers X ε, valid := truncLayers_layered X hε }

theorem truncModel_bound (X : Model q ℓ) {ε : ℝ} (hε : 0 < ε) :
    (truncModel X hε).bound = X.bound := rfl

theorem truncModel_score (X : Model q ℓ) {ε : ℝ} (hε : 0 < ε) :
    X.score X.d ≤ (truncModel X hε).score X.d + ε := by
  have hc : (0 : ℝ) < Fintype.card (ZMod q) := by exact_mod_cast Fintype.card_pos
  have hlayer : ∀ i, prefixMass (X.layers i) X.d ≤ prefixMass (truncLayers X ε i) X.d + ε := by
    intro i
    unfold prefixMass
    rw [div_add' _ _ _ hc.ne', div_le_div_iff_of_pos_right hc]
    calc
      ∑ g, intervalMass (X.layers i g) X.d ≤
          ∑ g : ZMod q, (intervalMass (truncLayers X ε i g) X.d + ε) := by
        refine Finset.sum_le_sum fun g _ => ?_
        refine (intervalMass_le_inter_Ici_add (X.layers i g) hε.le X.d).trans ?_
        gcongr
        exact intervalMass_mono subset_union_left X.d
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_comm]
  change layerMass (ℓ - 1) X.layers X.d ≤ layerMass (ℓ - 1) (truncLayers X ε) X.d + ε
  unfold layerMass
  have hn : (0 : ℝ) < ((ℓ - 1 + 1 : ℕ) : ℝ) := by positivity
  rw [div_add' _ _ _ hn.ne', div_le_div_iff_of_pos_right hn]
  calc
    ∑ i ∈ Finset.range (ℓ - 1 + 1), prefixMass (X.layers i) X.d ≤
        ∑ i ∈ Finset.range (ℓ - 1 + 1), (prefixMass (truncLayers X ε i) X.d + ε) :=
      Finset.sum_le_sum fun i _ => hlayer i
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm]

theorem truncModel_zero_time (X : Model q ℓ) {ε : ℝ} (hε : 0 < ε) (i : ℕ) (g : ZMod q)
    (h : (0 : ℝ) ∈ (truncModel X hε).layers i g) : i = 0 ∧ g = 0 := by
  rcases h with ⟨-, h⟩ | ⟨hi, hg, -⟩
  · exact absurd (mem_Ici.mp h) (not_le.mpr hε)
  · exact ⟨hi, hg⟩

theorem truncModel_pos_ge (X : Model q ℓ) {ε : ℝ} (hε : 0 < ε) {i : ℕ} {g : ZMod q} {t : ℝ}
    (ht : t ∈ (truncModel X hε).layers i g) (htp : 0 < t) : ε ≤ t := by
  rcases ht with ⟨-, h⟩ | ⟨-, -, rfl⟩
  · exact h
  · exact absurd htp (lt_irrefl 0)

/-! ### First clock -/

/-- A fibre with positive mass on `[0, d]` has a point in `(0, d]`. -/
theorem exists_pos_point {A : Set ℝ} {d : ℝ} (h : 0 < intervalMass A d) :
    ∃ t ∈ A, 0 < t ∧ t ≤ d := by
  by_contra hn
  push Not at hn
  have hsub : A ∩ Icc 0 d ⊆ {0} := by
    rintro t ⟨ht, ht0, htd⟩
    by_contra hne
    exact absurd (hn t ht (lt_of_le_of_ne ht0 (Ne.symm hne))) (not_lt.mpr htd)
  have : intervalMass A d = 0 := by
    unfold intervalMass
    rw [measure_mono_null hsub (Real.volume_singleton), ENNReal.toReal_zero]
  linarith

theorem exists_clock (X : Model q ℓ) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∃ g, 0 < intervalMass ((truncModel X hε).layers 0 g) X.d) :
    ∃ a : ℝ, ∃ ρ : ZMod q, 0 < a ∧ a ≤ (truncModel X hε).d ∧ a ∈ (truncModel X hε).layers 0 ρ ∧
      ∀ g t, t ∈ (truncModel X hε).layers 0 g → 0 < t → a ≤ t := by
  set Y := truncModel X hε with hY
  have hYd : Y.d = X.d := rfl
  let S : Set ℝ := ⋃ g : ZMod q, (Y.layers 0 g ∩ Icc ε X.d)
  have hSc : IsCompact S :=
    isCompact_iUnion fun g => (isCompact_Icc).inter_left (Y.valid.closed 0 (Nat.zero_le _) g)
  obtain ⟨g0, hg0⟩ := hpos
  obtain ⟨t0, ht0, ht0p, ht0d⟩ := exists_pos_point hg0
  have hSn : S.Nonempty :=
    ⟨t0, mem_iUnion.mpr ⟨g0, ht0, truncModel_pos_ge X hε ht0 ht0p, ht0d⟩⟩
  have ha := hSc.sInf_mem hSn
  obtain ⟨ρ, haρ, haε, had⟩ := mem_iUnion.mp ha
  have hbdd : BddBelow S := hSc.bddBelow
  refine ⟨sInf S, ρ, lt_of_lt_of_le hε haε, had, haρ, ?_⟩
  intro g t ht htp
  by_cases htd : t ≤ X.d
  · exact csInf_le hbdd (mem_iUnion.mpr ⟨g, ht, truncModel_pos_ge X hε ht htp, htd⟩)
  · exact had.trans (le_of_lt (lt_of_not_ge htd))

/-! ### Proposition 8.47 -/

theorem topMass_le_bottomMass (X : Model q ℓ) : X.topMass ≤ X.bottomMass :=
  prefixMass_mono_fibre (fun g => X.valid.nested 0 (ℓ - 1) (Nat.zero_le _) le_rfl g) X.d

theorem exists_mass_label (X : Model q ℓ) (h : 0 < X.bottomMass) :
    ∃ g, 0 < intervalMass (X.layers 0 g) X.d := by
  by_contra hn
  push Not at hn
  have : X.bottomMass ≤ 0 := by
    unfold Model.bottomMass prefixMass
    exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun g _ => hn g) (Nat.cast_nonneg _)
  linarith

/-- **Proposition 8.47** in Lean form: an unpaid model whose smaller-label models are all paid yields a reduced
unpaid model with the same labels, layer count, target and cutoff. -/
theorem exists_reduced (h1 : SmallCutoffPaid) (h6 : ZeroTopPaid) (X : Model q ℓ)
    (ih : MinimalBelow q) (hu : ¬ X.Paid) :
    ∃ Y : Model q ℓ, Reduced Y ∧ ¬ Y.Paid ∧ Y.eta = X.eta ∧ Y.d = X.d := by
  have hprimes := unique_active_prime X ih hu
  have hd1 : 1 / ((ℓ - 2 : ℕ) : ℝ) < X.d := lt_of_not_ge fun h => hu (h1 q ℓ X h)
  have hgap : 0 < X.score X.d - X.bound := by
    unfold Model.Paid at hu
    linarith [lt_of_not_ge hu]
  set ε := (X.score X.d - X.bound) / 2 with hεdef
  have hε : 0 < ε := half_pos hgap
  set Y := truncModel X hε with hYdef
  have hYu : ¬ Y.Paid := by
    intro hp
    have hs := truncModel_score X hε
    change Y.score X.d ≤ Y.bound at hp
    rw [truncModel_bound] at hp
    linarith
  have htop : 0 < Y.topMass := by
    by_contra hn
    exact hYu (h6 q ℓ Y (le_antisymm (not_lt.mp hn)
      (Erdos361.W0Foundations.prefixMass_nonneg (Y.layers (ℓ - 1)) Y.d)))
  have hbot : 0 < Y.bottomMass := lt_of_lt_of_le htop (topMass_le_bottomMass Y)
  have hgen : AddSubgroup.closure (massLabels Y) = ⊤ := by
    by_contra hne
    set H := AddSubgroup.closure (massLabels Y)
    have hs : massLabels Y ⊆ H := AddSubgroup.subset_closure
    by_cases hη : Y.eta ∈ H
    · exact hYu (paid_of_restrict Y H hη hs (ih _ (card_lt_of_ne_top hne) ℓ _))
    · exact hYu (paid_of_eta_outside Y H hs hη)
  refine ⟨Y, ⟨hd1, hprimes, truncModel_zero_time X hε,
    exists_clock X hε (exists_mass_label Y hbot), htop, hgen⟩, hYu, rfl, rfl⟩

/-- The new induction: everything is paid once reduced models are paid. -/
theorem allPaid_of_reduced (h1 : SmallCutoffPaid) (h6 : ZeroTopPaid) (hR : ReducedPaid) :
    AllPaid := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro ℓ inst X
    have ihm : MinimalBelow q := fun m hm ℓ _ Y => ih m hm ℓ Y
    by_contra hu
    obtain ⟨Y, hY, hYu, -, -⟩ := exists_reduced h1 h6 X ihm hu
    exact hYu (hR q ℓ Y hY ihm)

/-- The statement of `CoreJiaLive.original`, from the reduced obligation and the exits (E1), (E6). -/
theorem original_of_reduced (h1 : SmallCutoffPaid) (h6 : ZeroTopPaid) (hR : ReducedPaid) :
    Erdos361.Final.CoreJia :=
  allPaid_iff_original.mp (allPaid_of_reduced h1 h6 hR)

/-- Split form for the assembly (block A): the upper window (Thm 8.221) pays reduced models with `d ≥ 1/3`,
the windows 8.7–8.11 pay reduced models with `d < 1/3` (Def 8.46 proper). -/
theorem original_of_reduced_split (h1 : SmallCutoffPaid) (h6 : ZeroTopPaid)
    (hU : ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), Reduced X → MinimalBelow q → 1 / 3 ≤ X.d →
      X.Paid)
    (hL : ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), Reduced X → MinimalBelow q → X.d < 1 / 3 →
      X.Paid) :
    Erdos361.Final.CoreJia := by
  refine original_of_reduced h1 h6 fun q ℓ _ X hX ih => ?_
  by_cases hd : 1 / 3 ≤ X.d
  · exact hU q ℓ X hX ih hd
  · exact hL q ℓ X hX ih (lt_of_not_ge hd)

/-- Variant where the upper window is supplied for *all* models (Thm 8.221 as stated in the paper). -/
theorem original_of_reduced_upper (h1 : SmallCutoffPaid) (h6 : ZeroTopPaid)
    (hU : ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), 1 / 3 ≤ X.d → X.Paid)
    (hL : ∀ (q ℓ : ℕ) [NeZero q] (X : Model q ℓ), Reduced X → MinimalBelow q → X.d < 1 / 3 →
      X.Paid) :
    Erdos361.Final.CoreJia :=
  original_of_reduced_split h1 h6 (fun q ℓ _ X _ _ hd => hU q ℓ X hd) hL

end Shortcut.W8

#print axioms Shortcut.W8.exists_reduced
#print axioms Shortcut.W8.allPaid_of_reduced
#print axioms Shortcut.W8.original_of_reduced
#print axioms Shortcut.W8.original_of_reduced_split
#print axioms Shortcut.W8.original_of_reduced_upper
