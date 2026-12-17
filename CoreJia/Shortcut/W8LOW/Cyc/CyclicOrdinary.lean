module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Shortcut.W8LOW.Cyc.GridSample
public import Shortcut.W8LOW.Cyc.LevCosets

@[expose] public section


/-! merged module `Shortcut.W8LOW.Cyc.CyclicOrdinary` (cj_cluster): `Shortcut.W8LOW.Cyc.Approx`, `Shortcut.W8LOW.Cyc.Envelope`, `Shortcut.W8LOW.Cyc.CyclicSubgroup`, `Shortcut.W8LOW.Cyc.CyclicCoordinates`, `Shortcut.W8LOW.Cyc.GcdNormalize`, `Shortcut.W8LOW.Cyc.LevKappa`, `Shortcut.W8LOW.Cyc.LevReflection`, `Shortcut.W8LOW.Cyc.LevGrowth`, `Shortcut.W8LOW.Cyc.Arithmetic`, `Shortcut.W8LOW.Cyc.FiniteObstruction`, `Shortcut.W8LOW.Cyc.CyclicUpper`, `Shortcut.W8LOW.Cyc.Lev`, `Shortcut.W8LOW.Cyc.CyclicOrdinary` -/

section
-- from `Shortcut.W8LOW.Cyc.Approx`
@[expose] public section

/-!
# Stable perturbation of a target-avoiding additive family

These are the topological and additive ingredients of the direct-grid proof.
No statement about CoreJia, an extremal supremum, or a Frobenius bound is used.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set MeasureTheory

namespace Shortcut.W8LOW.Cyc

/-- Closedness gives an honest open gap at the forbidden target time. -/
theorem exists_target_gap {S : Set ℝ} (hclosed : IsClosed S) (havoid : (1 : ℝ) ∉ S) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, |x - 1| < η → x ∉ S := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 1 havoid
  refine ⟨η, hη, ?_⟩
  intro x hx
  apply hball
  simpa only [Metric.mem_ball, Real.dist_eq] using hx

/-- Additivity of a family extends to all finite labelled sums. -/
theorem sum_mem_family {G ι : Type*} [AddCommGroup G]
    (Ω : G → Set ℝ) (horigin : (0 : ℝ) ∈ Ω 0)
    (hadd : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h))
    (I : Finset ι) (x : ι → ℝ) (c : ι → G)
    (hx : ∀ i ∈ I, x i ∈ Ω (c i)) :
    (∑ i ∈ I, x i) ∈ Ω (∑ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using horigin
  | @insert a I ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hadd _ _ _ _ (hx a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)))

/-- A uniform perturbation radius preserves avoidance of a sum with time one.

The support starts at `ε`; the radius is less than `ε/2`, so every perturbed
summand is at least `ε/2`. Hence a sum of time one has at most `2/ε` terms.
The explicit inequality `2*ρ < ε*η` keeps the total error inside the target gap.
-/
theorem perturbed_sum_avoids {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (Ω : G → Set ℝ) (ν : G)
    (horigin : (0 : ℝ) ∈ Ω 0)
    (hadd : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h))
    {ε ρ η : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hsmall : ρ < ε / 2) (hbudget : 2 * ρ < ε * η)
    (hgap : ∀ z : ℝ, |z - 1| < η → z ∉ Ω ν)
    (t x : ι → ℝ) (c : ι → G)
    (hx : ∀ i, x i ∈ Ω (c i)) (hstart : ∀ i, ε ≤ x i)
    (hnear : ∀ i, |t i - x i| < ρ)
    (htotal : ∑ i, t i = 1) (hlabel : ∑ i, c i = ν) : False := by
  classical
  have htime : ∀ i, ε / 2 ≤ t i := by
    intro i
    have hlo := (abs_lt.mp (hnear i)).1
    have hxi := hstart i
    linarith
  have hcard : (Fintype.card ι : ℝ) * (ε / 2) ≤ 1 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => htime i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, htotal] using h
  have hcard' : (Fintype.card ι : ℝ) ≤ 2 / ε := by
    apply (le_div_iff₀ hε).mpr
    nlinarith
  have herror : |(∑ i, x i) - 1| ≤ (Fintype.card ι : ℝ) * ρ := by
    rw [← htotal, ← Finset.sum_sub_distrib]
    calc
      |∑ i, (x i - t i)| ≤ ∑ i, |x i - t i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, ρ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_sub_comm]
        exact (hnear i).le
      _ = (Fintype.card ι : ℝ) * ρ := by simp
  have herrorlt : (Fintype.card ι : ℝ) * ρ < η := by
    calc
      (Fintype.card ι : ℝ) * ρ ≤ (2 / ε) * ρ := mul_le_mul_of_nonneg_right hcard' hρ
      _ < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hε]
        nlinarith
  have hmem := sum_mem_family Ω horigin hadd Finset.univ x c (fun i _ => hx i)
  rw [hlabel] at hmem
  exact hgap _ (herror.trans_lt herrorlt) hmem

/-- Real interval mass lost by deleting `[0,ε)` is at most `ε`. -/
theorem truncated_mass_lower (S : Set ℝ) {d ε : ℝ}
    (hε : 0 ≤ ε) (hεd : ε ≤ d) :
    volume.real (S ∩ Icc 0 d) ≤ volume.real (S ∩ Icc ε d) + ε := by
  have hsub : S ∩ Icc 0 d ⊆ (S ∩ Icc ε d) ∪ Icc 0 ε := by
    intro x hx
    by_cases hxe : ε ≤ x
    · exact Or.inl ⟨hx.1, hxe, hx.2.2⟩
    · exact Or.inr ⟨hx.2.1, (not_le.mp hxe).le⟩
  calc
    volume.real (S ∩ Icc 0 d) ≤ volume.real ((S ∩ Icc ε d) ∪ Icc 0 ε) := by
      refine measureReal_mono hsub ?_
      apply measure_ne_top_of_subset
        (show (S ∩ Icc ε d) ∪ Icc 0 ε ⊆ Icc 0 d from ?_)
        (by simp)
      intro x hx
      rcases hx with hx | hx
      · exact ⟨hε.trans hx.2.1, hx.2.2⟩
      · exact ⟨hx.1, hx.2.trans hεd⟩
    _ ≤ volume.real (S ∩ Icc ε d) + volume.real (Icc 0 ε) := measureReal_union_le _ _
    _ = volume.real (S ∩ Icc ε d) + ε := by simp [Real.volume_real_Icc, hε]


/-- The perturbation lemma applies to the entire additive monoid generated by
sampled positive integers.  Zeros are removed from a closure representation
before choosing nearby points, so no lower-support assumption is imposed on 0. -/
theorem sampled_closure_avoids {G : Type*} [AddCommGroup G]
    (Ω : G → Set ℝ) (ν : G) (φ : ℕ →+ G)
    (horigin : (0 : ℝ) ∈ Ω 0)
    (hadd : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h))
    {ε ρ η : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hsmall : ρ < ε / 2) (hbudget : 2 * ρ < ε * η)
    (hgap : ∀ z : ℝ, |z - 1| < η → z ∉ Ω ν)
    (A : Finset ℕ) (N : ℕ) (hN : 0 < N) (hlabel : φ N = ν)
    (hpoint : ∀ a ∈ A, a ≠ 0 →
      ∃ x : ℝ, x ∈ Ω (φ a) ∧ ε ≤ x ∧ |(a : ℝ) / N - x| < ρ) :
    N ∉ AddSubmonoid.closure (A : Set ℕ) := by
  classical
  intro hclosure
  obtain ⟨l, hlA, hlsum⟩ := AddSubmonoid.exists_list_of_mem_closure hclosure
  let l' := l.filter (fun a => a != 0)
  have hsum : l'.sum = N := by simpa [l'] using hlsum
  have hmem : ∀ a ∈ l', a ∈ A ∧ a ≠ 0 := by
    intro a ha
    have hp := List.mem_filter.mp ha
    exact ⟨hlA a hp.1, by simpa using hp.2⟩
  let a : Fin l'.length → ℕ := fun i => l'[i.val]
  have ha : ∀ i, a i ∈ A ∧ a i ≠ 0 := by
    intro i
    exact hmem _ (List.getElem_mem i.isLt)
  have hasum : (∑ i, a i) = N := by simpa [a] using hsum
  choose x hx hxε hxnear using fun i => hpoint (a i) (ha i).1 (ha i).2
  have htime : (∑ i, (a i : ℝ) / (N : ℝ)) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hasum]
    exact div_self (by exact_mod_cast hN.ne')
  have hlabels : (∑ i, φ (a i)) = ν := by
    rw [← map_sum, hasum, hlabel]
  exact perturbed_sum_avoids Ω ν horigin hadd hε hρ hsmall hbudget hgap
    (fun i => (a i : ℝ) / N) x (fun i => φ (a i)) hx hxε hxnear htime hlabels


/-- Truncation loses at most `ε` after normalizing by the number of labels. -/
theorem normalized_truncated_mass_lower {G : Type*} [Fintype G] [Nonempty G]
    (Ω : G → Set ℝ) {d ε : ℝ} (hε : 0 ≤ ε) (hεd : ε ≤ d) :
    (∑ g, volume.real (Ω g ∩ Icc 0 d)) / (Fintype.card G : ℝ) ≤
      (∑ g, volume.real (Ω g ∩ Icc ε d)) / (Fintype.card G : ℝ) + ε := by
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun g _ => truncated_mass_lower (Ω g) hε hεd)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  have hh := div_le_div_of_nonneg_right hs hc.le
  rw [add_div, mul_div_cancel_left₀ ε hc.ne'] at hh
  exact hh




end Shortcut.W8LOW.Cyc
end
end
end

section
-- from `Shortcut.W8LOW.Cyc.Envelope`
@[expose] public section

/-!
Elementary supremum facts used by the independent cyclic proof.  The expressions
below are verbatim the right-hand-side definitions in Leanify.B5.Defs; no CoreJia
input is imported.
-/

set_option autoImplicit false
noncomputable section
open Set

namespace Shortcut.W8LOW.Cyc

theorem affine_term_le_max (d : ℝ) (k : ℕ) :
    (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ max d 0 := by
  have hden : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  rw [div_le_iff₀ hden]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hd : 0 ≤ d
  · rw [max_eq_left hd]
    have hp : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) * d := by positivity
    nlinarith
  · rw [max_eq_right (not_le.mp hd).le]
    have hp : ((k : ℝ) + 1) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hd).le
    nlinarith

theorem affine_family_bddAbove (d : ℝ) :
    BddAbove (Set.range fun k : ℕ =>
      (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  refine ⟨max d 0, ?_⟩
  rintro x ⟨k, rfl⟩
  exact affine_term_le_max d k

theorem affine_line_le_sup (d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (2 * (k : ℝ) * d - 1) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
      sSup (Set.range fun j : ℕ =>
        (2 * ((j : ℝ) + 1) * d - 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := le_csSup (affine_family_bddAbove d) (Set.mem_range_self j)
  simpa only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one,
    show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring] using h

theorem subgroup_density_le_one {G : Type*} [AddCommGroup G] [Finite G]
    (K : AddSubgroup G) : (Nat.card K : ℝ) / (Nat.card G : ℝ) ≤ 1 := by
  have hc : Nat.card K ≤ Nat.card G := Nat.card_le_card_of_injective
    (fun x : K => (x : G)) Subtype.val_injective
  have hpos : 0 < (Nat.card G : ℝ) := by exact_mod_cast (Nat.card_pos (α := G))
  rw [div_le_iff₀ hpos]
  rw [one_mul]
  exact_mod_cast hc

theorem avoiding_densities_bddAbove {G : Type*} [AddCommGroup G] [Finite G]
    (ν : G) : BddAbove ({0} ∪ {x : ℝ | ∃ K : AddSubgroup G,
      ν ∉ K ∧ x = (Nat.card K : ℝ) / (Nat.card G : ℝ)}) := by
  refine ⟨1, ?_⟩
  rintro x (hx | ⟨K, _, rfl⟩)
  · simp only [Set.mem_singleton_iff] at hx
    subst x
    norm_num
  · exact subgroup_density_le_one K

theorem avoiding_density_nonneg {G : Type*} [AddCommGroup G] [Finite G]
    (ν : G) : 0 ≤ sSup ({0} ∪ {x : ℝ | ∃ K : AddSubgroup G,
      ν ∉ K ∧ x = (Nat.card K : ℝ) / (Nat.card G : ℝ)}) := by
  exact le_csSup (avoiding_densities_bddAbove ν) (Or.inl rfl)

theorem subgroup_density_le_sup {G : Type*} [AddCommGroup G] [Finite G]
    (ν : G) (K : AddSubgroup G) (hν : ν ∉ K) :
    (Nat.card K : ℝ) / (Nat.card G : ℝ) ≤
      sSup ({0} ∪ {x : ℝ | ∃ L : AddSubgroup G,
        ν ∉ L ∧ x = (Nat.card L : ℝ) / (Nat.card G : ℝ)}) := by
  exact le_csSup (avoiding_densities_bddAbove ν) (Or.inr ⟨K, hν, rfl⟩)

/-- A residue class contains arbitrarily large positive integers. -/
theorem exists_large_nat_in_residue {q : ℕ} [NeZero q] (ν : ZMod q) (R : ℝ) :
    ∃ N : ℕ, 0 < N ∧ R < (N : ℝ) ∧ (N : ZMod q) = ν := by
  obtain ⟨t, ht⟩ := exists_nat_gt (max R 0)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ht0 : 0 < t := by
    have : (0 : ℝ) < t := (le_max_right R 0).trans_lt ht
    exact_mod_cast this
  refine ⟨ν.val + q * t, ?_, ?_, ?_⟩
  · nlinarith
  · have hNt : t ≤ ν.val + q * t := by nlinarith
    have hcast : (t : ℝ) ≤ (ν.val + q * t : ℕ) := by exact_mod_cast hNt
    exact ((le_max_left R 0).trans_lt ht).trans_le hcast
  · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]


end Shortcut.W8LOW.Cyc
end
end
end

section
-- from `Shortcut.W8LOW.Cyc.CyclicSubgroup`
@[expose] public section

/-!
# The subgroup obstruction in the cyclic sampling argument

This module proves only the finite-group step.  It does not assert the
analytic bound or import any CoreJia theorem.
-/

noncomputable section

namespace Shortcut.W8LOW.Cyc

/-- The subgroup of multiples of `g` in the cyclic group of order `q`. -/
def multiples (q g : ℕ) : AddSubgroup (ZMod q) :=
  (nsmulAddMonoidHom (α := ZMod q) g).range

/-- If `g ∣ q`, membership of an integer in the multiples subgroup is exactly
ordinary integer divisibility by `g`. -/
theorem natCast_mem_multiples_iff {q g N : ℕ} (hg : g ∣ q) :
    (N : ZMod q) ∈ multiples q g ↔ g ∣ N := by
  constructor
  · rintro ⟨x, hx⟩
    change g • x = (N : ZMod q) at hx
    have h := congrArg (ZMod.castHom hg (ZMod g)) hx
    have hz : (N : ZMod g) = 0 := by
      simpa only [map_nsmul, map_natCast, nsmul_eq_mul, map_mul,
        ZMod.natCast_self, zero_mul] using h.symm
    exact (ZMod.natCast_eq_zero_iff N g).mp hz
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ZMod q), ?_⟩
    change g • (k : ZMod q) = ((g * k : ℕ) : ZMod q)
    simp only [nsmul_eq_mul, Nat.cast_mul]

theorem natCast_not_mem_multiples {q g N : ℕ}
    (hg : g ∣ q) (hN : ¬ g ∣ N) :
    (N : ZMod q) ∉ multiples q g := by
  simpa only [natCast_mem_multiples_iff hg] using hN

/-- The exact subgroup cardinality; `g ∣ q` removes the gcd in the general
cyclic-group image-cardinality theorem. -/
theorem card_multiples {q : ℕ} [NeZero q] {g : ℕ} (hg : g ∣ q) :
    Nat.card (multiples q g) = q / g := by
  simpa only [multiples, Nat.card_zmod, Nat.gcd_eq_right hg] using
    IsAddCyclic.card_nsmulAddMonoidHom_range (ZMod q) g

/-- The normalized size is `1/g`, with division now in the real numbers. -/
theorem density_multiples {q : ℕ} [NeZero q] {g : ℕ} (hg : g ∣ q) :
    (Nat.card (multiples q g) : ℝ) / (Nat.card (ZMod q) : ℝ) = 1 / (g : ℝ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  rw [card_multiples hg, Nat.card_zmod, Nat.cast_div_charZero hg]
  calc
    ((q : ℝ) / g) / q = ((q : ℝ) / q) / g := by ring
    _ = 1 / (g : ℝ) := by rw [div_self hq]

/-- A single object supplies both the target-avoidance witness and the exact
density needed by the sampling proof's gcd branch. -/
theorem exists_avoiding_subgroup {q : ℕ} [NeZero q] {g N : ℕ}
    (hg : g ∣ q) (hN : ¬ g ∣ N) :
    ∃ K : AddSubgroup (ZMod q),
      (N : ZMod q) ∉ K ∧
      (Nat.card K : ℝ) / (Nat.card (ZMod q) : ℝ) = 1 / (g : ℝ) := by
  exact ⟨multiples q g, natCast_not_mem_multiples hg hN, density_multiples hg⟩

/-- The witness transfers to an arbitrary presentation of the cyclic group.
No theorem about `ordinarySup` needs to be transported. -/
theorem exists_avoiding_subgroup_of_equiv {q : ℕ} [NeZero q]
    {G : Type*} [AddCommGroup G] (e : ZMod q ≃+ G) {g N : ℕ}
    (hg : g ∣ q) (hN : ¬ g ∣ N) :
    ∃ K : AddSubgroup G,
      e (N : ZMod q) ∉ K ∧
      (Nat.card K : ℝ) / (Nat.card G : ℝ) = 1 / (g : ℝ) := by
  obtain ⟨K, hK, hden⟩ := exists_avoiding_subgroup hg hN
  refine ⟨K.map e.toAddMonoidHom, ?_, ?_⟩
  · rintro ⟨x, hx, hxe⟩
    apply hK
    have hxN : x = (N : ZMod q) := e.injective hxe
    change x ∈ K at hx
    exact hxN ▸ hx
  · rw [AddSubgroup.card_map_of_injective e.injective,
      ← Nat.card_congr e.toEquiv]
    exact hden


end Shortcut.W8LOW.Cyc
end
end
end

section
-- from `Shortcut.W8LOW.Cyc.CyclicCoordinates`
@[expose] public section

/-!
# Coordinates for a finite cyclic label group

The sampling construction can use these coordinates on the labels alone.
No transport theorem for the supremum of model masses is needed.
-/

noncomputable section
open scoped BigOperators

namespace Shortcut.W8LOW.Cyc

/-- A finite cyclic group has cyclic coordinates with its actual cardinality. -/
def cyclicCoordinate (G : Type*) [AddCommGroup G] [Fintype G]
    (hG : IsAddCyclic G) : ZMod (Fintype.card G) ≃+ G := by
  exact (Nat.card_eq_fintype_card (α := G)) ▸ zmodAddCyclicAddEquiv hG


theorem cardinality_of_cyclicCoordinate {q : ℕ} [NeZero q]
    {G : Type*} [AddCommGroup G] [Fintype G] (e : ZMod q ≃+ G) :
    q = Fintype.card G := by
  simpa only [ZMod.card] using Fintype.card_congr e.toEquiv

/-- Relabeling the fibres permutes the finite mass sum. -/
theorem sum_cyclicCoordinate {q : ℕ} [NeZero q]
    {G : Type*} [AddCommGroup G] [Fintype G]
    (e : ZMod q ≃+ G) (f : G → ℝ) :
    (∑ i : ZMod q, f (e i)) = ∑ g : G, f g := by
  exact e.toEquiv.sum_comp f

/-- The normalized average is unchanged as well.  Apply this to the volume
of each physical fibre to obtain the sampling proof's mass identity. -/
theorem average_cyclicCoordinate {q : ℕ} [NeZero q]
    {G : Type*} [AddCommGroup G] [Fintype G]
    (e : ZMod q ≃+ G) (f : G → ℝ) :
    (∑ i : ZMod q, f (e i)) / (q : ℝ) =
      (∑ g : G, f g) / (Fintype.card G : ℝ) := by
  rw [sum_cyclicCoordinate e f, cardinality_of_cyclicCoordinate e]






end Shortcut.W8LOW.Cyc
end
end
end

section
-- from `Shortcut.W8LOW.Cyc.GcdNormalize`
@[expose] public section

/-!
# Removing the gcd from a finite set of nonnegative integers

All statements are unconditional algebraic lemmas about the actual finite
set and its additive closure.  The only hypothesis needed for gcd one is
that the original set contains a nonzero element.
-/

namespace Shortcut.W8LOW.Cyc

/-- Divide every element of the finite set by its genuine gcd. -/
def gcdNormalize (A : Finset ℕ) : Finset ℕ :=
  A.image (fun a => a / A.gcd id)

theorem gcd_dvd_mem {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) :
    A.gcd id ∣ a := by
  simpa only [id_eq] using (Finset.gcd_dvd (f := id) ha)



theorem gcd_pos_of_two_le_card {A : Finset ℕ} (hcard : 2 ≤ A.card) :
    0 < A.gcd id := by
  apply Nat.pos_of_ne_zero
  intro hg
  have hz := Finset.gcd_eq_zero_iff.mp hg
  have hs : A ⊆ {0} := by
    intro a ha
    exact Finset.mem_singleton.mpr (hz a ha)
  have hc := Finset.card_le_card hs
  simp only [Finset.card_singleton] at hc
  omega

/-- Division is injective on `A`, because each member is a multiple of the gcd.
This remains true even for the empty set or the singleton `{0}`. -/
theorem div_gcd_injOn (A : Finset ℕ) :
    Set.InjOn (fun a => a / A.gcd id) (A : Set ℕ) := by
  intro a ha b hb hab
  change a / A.gcd id = b / A.gcd id at hab
  calc
    a = (a / A.gcd id) * A.gcd id := (Nat.div_mul_cancel (gcd_dvd_mem ha)).symm
    _ = (b / A.gcd id) * A.gcd id := by rw [hab]
    _ = b := Nat.div_mul_cancel (gcd_dvd_mem hb)

theorem card_gcdNormalize (A : Finset ℕ) : (gcdNormalize A).card = A.card := by
  exact Finset.card_image_of_injOn (div_gcd_injOn A)


theorem zero_mem_gcdNormalize {A : Finset ℕ} (hzero : 0 ∈ A) :
    0 ∈ gcdNormalize A := by
  exact Finset.mem_image.mpr ⟨0, hzero, by simp⟩

theorem gcd_gcdNormalize_eq_one {A : Finset ℕ} {a : ℕ}
    (ha : a ∈ A) (hne : a ≠ 0) : (gcdNormalize A).gcd id = 1 := by
  rw [gcdNormalize, Finset.gcd_image]
  exact Finset.gcd_div_id_eq_one ha hne

theorem gcd_gcdNormalize_eq_one_of_two_le_card {A : Finset ℕ}
    (hcard : 2 ≤ A.card) : (gcdNormalize A).gcd id = 1 := by
  obtain ⟨a, ha, hne⟩ := Finset.gcd_ne_zero_iff.mp
    (ne_of_gt (gcd_pos_of_two_le_card hcard))
  exact gcd_gcdNormalize_eq_one ha hne


/-- Any upper bound for the original set scales down by its gcd. -/
theorem mem_gcdNormalize_le_div {A : Finset ℕ} {l b : ℕ}
    (hl : ∀ a ∈ A, a ≤ l) (hb : b ∈ gcdNormalize A) :
    b ≤ l / A.gcd id := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact Nat.div_le_div_right (hl a ha)


/-- Scaling an actual normalized word produces a word in the original set. -/
theorem gcd_mul_mem_closure {A : Finset ℕ} {b : ℕ}
    (hb : b ∈ AddSubmonoid.closure (gcdNormalize A : Set ℕ)) :
    A.gcd id * b ∈ AddSubmonoid.closure (A : Set ℕ) := by
  induction hb using AddSubmonoid.closure_induction with
  | mem b hb =>
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      rw [Nat.mul_div_cancel' (gcd_dvd_mem ha)]
      exact AddSubmonoid.subset_closure ha
  | zero =>
      simpa only [Nat.mul_zero] using (AddSubmonoid.zero_mem
        (AddSubmonoid.closure (A : Set ℕ)))
  | add x y hx hy ihx ihy =>
      simpa only [Nat.mul_add] using AddSubmonoid.add_mem
        (AddSubmonoid.closure (A : Set ℕ)) ihx ihy

theorem mem_closure_of_div_mem_gcdNormalize {A : Finset ℕ} {N : ℕ}
    (hdiv : A.gcd id ∣ N)
    (hN : N / A.gcd id ∈ AddSubmonoid.closure (gcdNormalize A : Set ℕ)) :
    N ∈ AddSubmonoid.closure (A : Set ℕ) := by
  have h := gcd_mul_mem_closure hN
  simpa only [Nat.mul_div_cancel' hdiv] using h


/-- Counting the distinct quotients gives the exact elementary size bound. -/
theorem card_le_div_add_one {A : Finset ℕ} {l : ℕ}
    (hl : ∀ a ∈ A, a ≤ l) : A.card ≤ l / A.gcd id + 1 := by
  have hs : gcdNormalize A ⊆ Finset.range (l / A.gcd id + 1) := by
    intro b hb
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_gcdNormalize_le_div hl hb))
  have hc := Finset.card_le_card hs
  simpa only [card_gcdNormalize, Finset.card_range] using hc



end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.LevKappa`
@[expose] public section

/-! The exact integer parameter used in Lev's finite-set theorem. -/

namespace Shortcut.W8LOW.Cyc

def levKappa (n l : ℕ) : ℕ := (l - 1) / (n - 2)

theorem max_pos_of_card_bound {n l : ℕ} (hn : 3 ≤ n) (hcard : n ≤ l + 1) :
    0 < l := by omega

theorem one_le_levKappa {n l : ℕ} (hn : 3 ≤ n) (hcard : n ≤ l + 1) :
    1 ≤ levKappa n l := by
  exact Nat.div_pos (by omega : n - 2 ≤ l - 1) (by omega : 0 < n - 2)

theorem levKappa_lower {n l : ℕ} (hl : 0 < l) :
    levKappa n l * (n - 2) + 1 ≤ l := by
  have h := Nat.div_mul_le_self (l - 1) (n - 2)
  dsimp [levKappa]
  omega

/-- This is the sharp upper integer inequality.  The increment argument only
needs the weaker version with an additional `+ 1`. -/
theorem levKappa_upper {n l : ℕ} (hn : 3 ≤ n) :
    l ≤ (levKappa n l + 1) * (n - 2) := by
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < n - 2)).mp
    (Nat.lt_succ_self ((l - 1) / (n - 2)))
  simp only [Nat.succ_eq_add_one] at h
  dsimp [levKappa]
  omega

theorem levKappa_spec {n l : ℕ} (hn : 3 ≤ n) (hcard : n ≤ l + 1) :
    0 < l ∧ 1 ≤ levKappa n l ∧
      levKappa n l * (n - 2) + 1 ≤ l ∧
      l ≤ (levKappa n l + 1) * (n - 2) + 1 := by
  have hl := max_pos_of_card_bound hn hcard
  exact ⟨hl, one_le_levKappa hn hcard, levKappa_lower hl,
    (levKappa_upper hn).trans (Nat.le_succ _)⟩


end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.LevReflection`
@[expose] public section

/-!
The elementary part of the discrete Lev conductor argument.

No Frobenius estimate is assumed here.  The final theorem turns a proved
eventual cardinality bound for iterated sumsets into membership in the
additive closure.  Its cardinality hypothesis still has to be supplied by
the finite Kneser / Lev increment argument.
-/

open scoped Pointwise

namespace Shortcut.W8LOW.Cyc

/-- Reflection at a missing sum gives a lower bound on the number of holes. -/
theorem missing_sum_le_twice_defect (S : Finset ℕ) (L T : ℕ)
    (hSL : ∀ x ∈ S, x ≤ L) (hTL : T ≤ L) (hT : T ∉ S + S) :
    T + 1 ≤ 2 * (L + 1 - S.card) := by
  classical
  let X := S ∩ Finset.range (T + 1)
  have hXT : ∀ x ∈ X, x ≤ T := by
    intro x hx
    have := Finset.mem_range.mp (Finset.mem_inter.mp hx).2
    omega
  have hXS : X ⊆ S := Finset.inter_subset_left
  have hXI : (X : Set ℕ).InjOn (fun x : ℕ => T - x) := by
    intro x hx y hy heq
    dsimp at heq
    have := hXT x hx
    have := hXT y hy
    omega
  have hdisj : Disjoint X (X.image (fun x : ℕ => T - x)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx'
    have hyT := hXT y hy
    have heq : x + y = T := by omega
    exact hT (Finset.mem_add.mpr ⟨x, hXS hx, y, hXS hy, heq⟩)
  have hU : X ∪ X.image (fun x : ℕ => T - x) ⊆ Finset.range (T + 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_inter.mp hx).2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (by omega)
  have hXcard : 2 * X.card ≤ T + 1 := by
    have hh := Finset.card_le_card hU
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hXI, Finset.card_range] at hh
    omega
  have hRsub : S \ Finset.range (T + 1) ⊆
      Finset.range (L + 1) \ Finset.range (T + 1) := by
    intro x hx
    have hxS := (Finset.mem_sdiff.mp hx).1
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr (by have := hSL x hxS; omega),
        (Finset.mem_sdiff.mp hx).2⟩
  have hRcard : (S \ Finset.range (T + 1)).card ≤ L - T := by
    have hh := Finset.card_le_card hRsub
    rw [Finset.card_sdiff_of_subset (Finset.range_mono (by omega)),
      Finset.card_range, Finset.card_range] at hh
    omega
  have hparts := Finset.card_sdiff_add_card_inter S (Finset.range (T + 1))
  change (S \ Finset.range (T + 1)).card + X.card = S.card at hparts
  omega

/-- Every element of an iterated sumset lies in the generated additive monoid. -/
theorem nsmul_mem_closure (A : Finset ℕ) :
    ∀ h : ℕ, ∀ x ∈ h • A, x ∈ AddSubmonoid.closure (A : Set ℕ) := by
  intro h
  induction h with
  | zero =>
      intro x hx
      simp only [zero_nsmul, Finset.mem_zero] at hx
      subst x
      exact (AddSubmonoid.closure (A : Set ℕ)).zero_mem
  | succ h ih =>
      intro x hx
      rw [succ_nsmul] at hx
      obtain ⟨y, hy, a, ha, rfl⟩ := Finset.mem_add.mp hx
      exact (AddSubmonoid.closure (A : Set ℕ)).add_mem (ih y hy)
        (AddSubmonoid.subset_closure ha)

/-- An upper bound on generators scales to an upper bound on an iterated sumset. -/
theorem nsmul_le_mul (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    ∀ h : ℕ, ∀ x ∈ h • A, x ≤ h * l := by
  intro h
  induction h with
  | zero =>
      intro x hx
      simpa only [zero_nsmul, Finset.mem_zero, zero_mul, Nat.le_zero] using hx
  | succ h ih =>
      intro x hx
      rw [succ_nsmul] at hx
      obtain ⟨y, hy, a, ha, rfl⟩ := Finset.mem_add.mp hx
      have := ih y hy
      have := hA a ha
      nlinarith

/-- A uniform bound `C` on twice the cardinality defect of large iterated
sumsets implies that every integer at least `C` is representable. -/
theorem mem_closure_of_eventual_card_growth (A : Finset ℕ) (l C h₀ : ℕ)
    (hl : 0 < l) (hA : ∀ a ∈ A, a ≤ l)
    (hgrowth : ∀ h ≥ h₀,
      2 * (h * l + 1) ≤ 2 * (h • A).card + C)
    (T : ℕ) (hCT : C ≤ T) :
    T ∈ AddSubmonoid.closure (A : Set ℕ) := by
  classical
  by_contra hT
  let h := max h₀ T
  have hh₀ : h₀ ≤ h := le_max_left _ _
  have hTh : T ≤ h := le_max_right _ _
  have hTL : T ≤ h * l := by
    calc
      T ≤ h := hTh
      _ = h * 1 := (Nat.mul_one h).symm
      _ ≤ h * l := Nat.mul_le_mul_left h hl
  have hmiss : T ∉ (h • A) + (h • A) := by
    intro hmem
    obtain ⟨x, hx, y, hy, heq⟩ := Finset.mem_add.mp hmem
    apply hT
    rw [← heq]
    exact (AddSubmonoid.closure (A : Set ℕ)).add_mem
      (nsmul_mem_closure A h x hx) (nsmul_mem_closure A h y hy)
  have hbound := nsmul_le_mul A l hA h
  have hreflection := missing_sum_le_twice_defect (h • A) (h * l) T
    hbound hTL hmiss
  have hcard : (h • A).card ≤ h * l + 1 := by
    calc
      (h • A).card ≤ (Finset.range (h * l + 1)).card :=
        Finset.card_le_card (fun x hx => Finset.mem_range.mpr
          (by have := hbound x hx; omega))
      _ = h * l + 1 := Finset.card_range _
  have hg := hgrowth h hh₀
  omega

end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.LevGrowth`
@[expose] public section

/-!
Exact arithmetic reduction from the Lev increment inequality to its
Frobenius conductor consequence.  The increment inequality is an explicit
hypothesis; this file does not assume a new axiom.
-/

open scoped Pointwise

namespace Shortcut.W8LOW.Cyc

/-- The sparse part of the quadratic cardinality estimate. -/
theorem quadratic_growth_of_increment (a : ℕ → ℕ) (n l k : ℕ)
    (hn : 2 ≤ n) (ha : n ≤ a 1)
    (hinc : ∀ j ≥ 2, a (j - 1) + min l (j * (n - 2) + 1) ≤ a j)
    (hkl : k * (n - 2) + 1 ≤ l) :
    ∀ j, 1 ≤ j → j ≤ k →
      j * (j + 1) * (n - 2) + 2 * (j + 1) ≤ 2 * a j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
      intro _
      have hn' : n = n - 2 + 2 := by omega
      nlinarith
  | succ j hj ih =>
      intro hjk
      have hjk' : j ≤ k := by omega
      have hmin : min l ((j + 1) * (n - 2) + 1) =
          (j + 1) * (n - 2) + 1 := by
        apply min_eq_right
        have hh := Nat.mul_le_mul_right (n - 2) hjk
        omega
      have hi := hinc (j + 1) (by omega)
      rw [Nat.add_sub_cancel, hmin] at hi
      have hp := ih hjk'
      nlinarith

/-- Past the transition index, each increment is at least the diameter. -/
theorem linear_growth_of_increment (a : ℕ → ℕ) (n l k : ℕ)
    (hk : 1 ≤ k)
    (hinc : ∀ j ≥ 2, a (j - 1) + min l (j * (n - 2) + 1) ≤ a j)
    (hlk : l ≤ (k + 1) * (n - 2) + 1) :
    ∀ t : ℕ, a k + t * l ≤ a (k + t) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      have hmin : min l ((k + t + 1) * (n - 2) + 1) = l := by
        apply min_eq_left
        have hh := Nat.mul_le_mul_right (n - 2) (show k + 1 ≤ k + t + 1 by omega)
        omega
      have hi := hinc (k + t + 1) (by omega)
      rw [Nat.add_sub_cancel, hmin] at hi
      calc
        a k + (t + 1) * l = (a k + t * l) + l := by ring
        _ ≤ a (k + t) + l := Nat.add_le_add_right ih l
        _ ≤ a (k + (t + 1)) := by simpa only [Nat.add_assoc] using hi

/-- Denominator-free eventual cardinality growth with an exact conductor
constant `C`. -/
theorem eventual_card_growth_of_increment (a : ℕ → ℕ) (n l k C : ℕ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (ha : n ≤ a 1)
    (hinc : ∀ j ≥ 2, a (j - 1) + min l (j * (n - 2) + 1) ≤ a j)
    (hkl : k * (n - 2) + 1 ≤ l)
    (hlk : l ≤ (k + 1) * (n - 2) + 1)
    (hC : C + k * (k + 1) * (n - 2) + 2 * k = 2 * k * l) :
    ∀ h ≥ k, 2 * (h * l + 1) ≤ 2 * a h + C := by
  intro h hkh
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkh
  have hquad := quadratic_growth_of_increment a n l k hn ha hinc hkl k hk le_rfl
  have hlinear := linear_growth_of_increment a n l k hk hinc hlk t
  nlinarith

/-- The exact Lev conductor constant, written over natural numbers. -/
def levConductor (n l k : ℕ) : ℕ :=
  k * (2 * l - (k + 1) * (n - 2) - 2)

theorem levConductor_identity (n l k : ℕ) (hk : 1 ≤ k)
    (hkl : k * (n - 2) + 1 ≤ l) :
    levConductor n l k + k * (k + 1) * (n - 2) + 2 * k = 2 * k * l := by
  have hk' : k = (k - 1) + 1 := by omega
  have hnonneg : (k + 1) * (n - 2) + 2 ≤ 2 * l := by
    nlinarith [Nat.zero_le ((k - 1) * (n - 2))]
  have hsub : 2 * l - (k + 1) * (n - 2) - 2 +
      (k + 1) * (n - 2) + 2 = 2 * l := by omega
  unfold levConductor
  nlinarith

/-- The remaining combinatorial input is displayed as `hinc`.  Once the
increment theorem is proved from finite Kneser, this theorem supplies the
exact Frobenius bound used by the cyclic sampling argument. -/
theorem mem_closure_of_lev_increment (A : Finset ℕ) (l k : ℕ)
    (hl : 0 < l) (hA : ∀ a ∈ A, a ≤ l)
    (hn : 2 ≤ A.card) (hk : 1 ≤ k)
    (hkl : k * (A.card - 2) + 1 ≤ l)
    (hlk : l ≤ (k + 1) * (A.card - 2) + 1)
    (hinc : ∀ j ≥ 2,
      ((j - 1) • A).card + min l (j * (A.card - 2) + 1) ≤ (j • A).card)
    (T : ℕ) (hCT : levConductor A.card l k ≤ T) :
    T ∈ AddSubmonoid.closure (A : Set ℕ) := by
  apply mem_closure_of_eventual_card_growth A l (levConductor A.card l k) k hl hA
    (eventual_card_growth_of_increment (fun j => (j • A).card) A.card l k
      (levConductor A.card l k) hn hk (by simp) hinc hkl hlk
      (levConductor_identity A.card l k hk hkl)) T hCT

end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.Arithmetic`
@[expose] public section

/-!
# Quantitative arithmetic for the cyclic ordinary upper bound

These lemmas isolate the elementary, finite-N part of the sampling argument.
They do not assume the desired ordinary bound, a Frobenius theorem, or any
CoreJia input. The discrete Frobenius theorem and the analytic sampling
construction must still be supplied by separate modules.
-/

set_option autoImplicit false

namespace Shortcut.W8LOW.Cyc

/-- Exact scaling identity for Lev's conductor threshold. -/
theorem scaled_lev_threshold_identity (k l n g : ℝ) :
    g * (k * (2 * l - (k + 1) * (n - 2) - 2)) =
      2 * k * (g * l) - k * (k + 1) * g * n + 2 * k ^ 2 * g := by
  ring





/-- A uniform upper bound for Lev's integer parameter, expressed over the reals.
The floor inequality supplies `hkfloor`; cardinality supplies `hk0`. -/
theorem lev_parameter_le {N u D k K n l : ℝ}
    (hN : 0 < N) (hu : 0 < u) (hk0 : 0 ≤ k)
    (hsize : N * u / 2 ≤ n - 2)
    (hkfloor : k * (n - 2) ≤ l - 1)
    (hl : l ≤ N * D)
    (hK : 2 * D / u ≤ K) : k ≤ K := by
  have hmul := mul_le_mul_of_nonneg_left hsize hk0
  have hscaled : N * (k * u) ≤ N * (2 * D) := by
    nlinarith
  have hku : k * u ≤ 2 * D := (mul_le_mul_iff_right₀ hN).mp hscaled
  exact ((le_div_iff₀ hu).mpr hku).trans hK

/-- One affine term below `h` gives a uniform strict margin whenever `u > h`. -/
theorem threshold_margin {k D u h : ℝ}
    (hk : 1 ≤ k) (hhu : h ≤ u)
    (hterm : (2 * k * D - 1) / (k * (k + 1)) ≤ h) :
    2 * k * D - k * (k + 1) * u ≤ 1 - 2 * (u - h) := by
  have hk0 : 0 ≤ k := by linarith
  have hkpos : 0 < k := by linarith
  have hp : 0 < k * (k + 1) := by positivity
  have hlin := (div_le_iff₀ hp).mp hterm
  have hp2 : 2 ≤ k * (k + 1) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ k - 1)
      (by linarith : 0 ≤ k + 2)]
  have hprod := mul_nonneg (by linarith : 0 ≤ k * (k + 1) - 2)
    (sub_nonneg.mpr hhu)
  nlinarith


/-- The direct downward-grid construction has an exact lower count, so there is
no interval-count error term at all. -/
theorem scaled_threshold_lt_of_exact_count {N k K g q n l d m Δ : ℝ}
    (hN : 0 < N) (hk : 1 ≤ k) (hkK : k ≤ K)
    (hg : 1 ≤ g) (hgq : g ≤ q) (hn : 0 ≤ n)
    (hl : l ≤ N * d) (hcount : N * m ≤ n)
    (hmargin : 2 * k * d - k * (k + 1) * m ≤ 1 - 2 * Δ)
    (hΔ : 0 < Δ) (hlarge : 2 * K ^ 2 * q < N * Δ) :
    2 * k * l - k * (k + 1) * g * n + 2 * k ^ 2 * g < N := by
  have hk0 : 0 ≤ k := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hp0 : 0 ≤ k * (k + 1) := by positivity
  have hk2 : k ^ 2 ≤ K ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkK) (by linarith : 0 ≤ K + k)]
  have hgn : n ≤ g * n := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ g - 1) hn]
  have hhead := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * k)
  have hnegative := mul_le_mul_of_nonneg_left hgn hp0
  have hmass := mul_le_mul_of_nonneg_left hcount hp0
  have herror : 2 * k ^ 2 * g ≤ 2 * K ^ 2 * q := by
    have ha := mul_le_mul_of_nonneg_right hk2 hg0
    have hb := mul_le_mul_of_nonneg_left hgq (sq_nonneg K)
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hmargin hN.le
  nlinarith [mul_pos hN hΔ]

end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.FiniteObstruction`
@[expose] public section

/-!
# Finite obstruction from a sampled ordinary model

The discrete conductor theorem remains an explicit input to this module.
No axiom or placeholder proof is introduced.  All other finite-set, gcd,
integer-floor, and real-error steps are carried out here.
-/

namespace Shortcut.W8LOW.Cyc

/-- The precise discrete theorem needed by the analytic sampling argument. -/
def DiscreteConductorBound : Prop :=
  ∀ (A : Finset ℕ) (l k : ℕ),
    0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
    3 ≤ A.card → 1 ≤ k → k * (A.card - 2) + 1 ≤ l →
    l ≤ (k + 1) * (A.card - 2) + 1 →
    ∀ T : ℕ, levConductor A.card l k ≤ T →
      T ∈ AddSubmonoid.closure (A : Set ℕ)

theorem finite_sample_contradiction
    (hLev : DiscreteConductorBound)
    (A : Finset ℕ) (q N : ℕ) (d m h δ K : ℝ)
    (hzero : 0 ∈ A) (hq : 0 < q) (hN : 0 < N)
    (hcard : 3 ≤ A.card) (hgq : A.gcd id ∣ q)
    (havoid : N ∉ AddSubmonoid.closure (A : Set ℕ))
    (hd : 0 < d) (hm : 0 < m)
    (hcount : (N : ℝ) * m + 1 ≤ (A.card : ℝ))
    (hsmall : 2 < (N : ℝ) * m)
    (hmax : ∀ a ∈ A, (a : ℝ) ≤ (N : ℝ) * d)
    (hdelta : δ * d < m) (hh : h < m)
    (hterm : ∀ k : ℕ, 1 ≤ k →
      (2 * (k : ℝ) * d - 1) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ h)
    (hobstruction : (¬ A.gcd id ∣ N) → 1 / ((A.gcd id : ℕ) : ℝ) ≤ δ)
    (hK : 2 * d / m ≤ K)
    (hlarge : 2 * K ^ 2 * (q : ℝ) < (N : ℝ) * (m - h)) : False := by
  let g : ℕ := A.gcd id
  let L : ℕ := A.max' ⟨0, hzero⟩
  let B : Finset ℕ := gcdNormalize A
  let l : ℕ := L / g
  let k : ℕ := levKappa A.card l
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hgpos : 0 < g := gcd_pos_of_two_le_card (by omega)
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hgpos
  have hgRpos : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hgqR : (g : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hgq
  have hLmem : L ∈ A := Finset.max'_mem _ _
  have hLmax : ∀ a ∈ A, a ≤ L := fun a ha => Finset.le_max' A a ha
  have hLbound : (L : ℝ) ≤ (N : ℝ) * d := hmax L hLmem
  have hLdiv : g ∣ L := gcd_dvd_mem hLmem
  have hlcast : (l : ℝ) = (L : ℝ) / (g : ℝ) := Nat.cast_div_charZero hLdiv
  have hcardBound : A.card ≤ l + 1 := card_le_div_add_one hLmax
  have hcardBoundR : (A.card : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hcardBound
  have hdiv : g ∣ N := by
    by_contra hbad
    have hδ := hobstruction hbad
    change 1 / (g : ℝ) ≤ δ at hδ
    have hquot : (L : ℝ) / g ≤ (N : ℝ) * d / g :=
      div_le_div_of_nonneg_right hLbound hgRpos.le
    have hδmul := mul_le_mul_of_nonneg_left hδ
      (mul_nonneg hNR.le hd.le)
    rw [hlcast] at hcardBoundR
    have hstrict : (N : ℝ) * (δ * d) < (N : ℝ) * m :=
      mul_lt_mul_of_pos_left hdelta hNR
    have hδquot : (N : ℝ) * d / g ≤ (N : ℝ) * (δ * d) := by
      calc
        (N : ℝ) * d / g = (N : ℝ) * d * (1 / g) := by ring
        _ ≤ (N : ℝ) * d * δ := hδmul
        _ = (N : ℝ) * (δ * d) := by ring
    linarith only [hcount, hcardBoundR, hquot, hδquot, hstrict]
  have hBzero : 0 ∈ B := zero_mem_gcdNormalize hzero
  have hBl : l ∈ B := Finset.mem_image.mpr ⟨L, hLmem, rfl⟩
  have hBmax : ∀ a ∈ B, a ≤ l := fun a ha => mem_gcdNormalize_le_div hLmax ha
  have hBcardEq : B.card = A.card := card_gcdNormalize A
  have hBgcd : B.gcd id = 1 := gcd_gcdNormalize_eq_one_of_two_le_card (by omega)
  have hBcard : 3 ≤ B.card := by omega
  obtain ⟨hlpos, hk, hkl, hlk⟩ := levKappa_spec hcard hcardBound
  change 1 ≤ k at hk
  change k * (A.card - 2) + 1 ≤ l at hkl
  change l ≤ (k + 1) * (A.card - 2) + 1 at hlk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnsub : 2 ≤ A.card := by omega
  have hklR : (k : ℝ) * ((A.card - 2 : ℕ) : ℝ) + 1 ≤ (l : ℝ) := by
    exact_mod_cast hkl
  rw [Nat.cast_sub hnsub] at hklR
  norm_num only [Nat.cast_ofNat] at hklR
  have hlL : l ≤ L := Nat.div_le_self L g
  have hlLR : (l : ℝ) ≤ L := by exact_mod_cast hlL
  have hsize : (N : ℝ) * m / 2 ≤ (A.card : ℝ) - 2 := by linarith only [hcount, hsmall]
  have hkfloor : (k : ℝ) * ((A.card : ℝ) - 2) ≤ (L : ℝ) - 1 := by
    linarith only [hklR, hlLR]
  have hkK : (k : ℝ) ≤ K := lev_parameter_le hNR hm (by positivity)
    hsize hkfloor hLbound hK
  have hmargin : 2 * (k : ℝ) * d - (k : ℝ) * ((k : ℝ) + 1) * m ≤
      1 - 2 * (m - h) := threshold_margin hkR hh.le (hterm k hk)
  have hthreshold :
      2 * (k : ℝ) * (L : ℝ) - (k : ℝ) * ((k : ℝ) + 1) *
        (g : ℝ) * (A.card : ℝ) + 2 * (k : ℝ) ^ 2 * (g : ℝ) < (N : ℝ) :=
    scaled_threshold_lt_of_exact_count hNR hkR hkK hgR hgqR (by positivity)
      hLbound (by linarith) hmargin (by linarith) hlarge
  let C : ℕ := levConductor A.card l k
  have hCnat : C + k * (k + 1) * (A.card - 2) + 2 * k = 2 * k * l :=
    levConductor_identity A.card l k hk hkl
  have hCR : (C : ℝ) + (k : ℝ) * ((k : ℝ) + 1) * ((A.card - 2 : ℕ) : ℝ) +
      2 * (k : ℝ) = 2 * (k : ℝ) * (l : ℝ) := by exact_mod_cast hCnat
  rw [Nat.cast_sub hnsub] at hCR
  norm_num only [Nat.cast_ofNat] at hCR
  have hCformula : (C : ℝ) = (k : ℝ) *
      (2 * (l : ℝ) - ((k : ℝ) + 1) * ((A.card : ℝ) - 2) - 2) := by
    nlinarith only [hCR]
  have hscale : g * l = L := Nat.mul_div_cancel' hLdiv
  have hscaleR : (g : ℝ) * (l : ℝ) = (L : ℝ) := by exact_mod_cast hscale
  have hscaled : (g : ℝ) * (C : ℝ) =
      2 * (k : ℝ) * (L : ℝ) - (k : ℝ) * ((k : ℝ) + 1) *
        (g : ℝ) * (A.card : ℝ) + 2 * (k : ℝ) ^ 2 * (g : ℝ) := by
    rw [hCformula, scaled_lev_threshold_identity, hscaleR]
  have hGC : g * C < N := by
    have hreal : (g : ℝ) * (C : ℝ) < (N : ℝ) := by rwa [hscaled]
    exact_mod_cast hreal
  have hCbound : C ≤ N / g :=
    (Nat.le_div_iff_mul_le hgpos).mpr (by simpa only [Nat.mul_comm] using hGC.le)
  have hklB : k * (B.card - 2) + 1 ≤ l := by simpa only [hBcardEq] using hkl
  have hlkB : l ≤ (k + 1) * (B.card - 2) + 1 := by simpa only [hBcardEq] using hlk
  have hCBound : levConductor B.card l k ≤ N / g := by
    simpa only [hBcardEq] using hCbound
  have hnormalized := hLev B l k hBzero hBl hBmax hBgcd hBcard hk hklB hlkB
    (N / g) hCBound
  exact havoid (mem_closure_of_div_mem_gcdNormalize hdiv hnormalized)


end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.CyclicUpper`
@[expose] public section

/-!
# The continuous cyclic bound from finite integer growth

A single finite grid suffices.  No approximation by finite unions of intervals,
no limiting sequence, and no continuity theorem for the extremal envelope is
needed.  The explicit discrete input is supplied by the independent Lev module.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set MeasureTheory

namespace Shortcut.W8LOW.Cyc

/-- The analytic reduction in arbitrary cyclic coordinates.  Only the target
fibre needs to be closed.  The two real bounds are abstract: one dominates each
affine term, and the other dominates the size of every target-avoiding subgroup. -/
theorem family_upper_in_coordinates (hLev : DiscreteConductorBound)
    {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G] [Fintype G]
    (e : ZMod q ≃+ G) (Ω : G → Set ℝ) (ν : G)
    (horigin : (0 : ℝ) ∈ Ω 0)
    (hadd : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h))
    (hclosed : IsClosed (Ω ν)) (havoid : (1 : ℝ) ∉ Ω ν)
    (d h δ : ℝ) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hterm : ∀ k : ℕ, 1 ≤ k →
      (2 * (k : ℝ) * d - 1) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ h)
    (hsubgroup : ∀ H : AddSubgroup G, ν ∉ H →
      (Nat.card H : ℝ) / (Nat.card G : ℝ) ≤ δ) :
    (∑ j : ZMod q, volume.real (Ω (e j) ∩ Icc 0 d)) / q ≤ max h (δ * d) := by
  classical
  let μ := (∑ j : ZMod q, volume.real (Ω (e j) ∩ Icc 0 d)) / (q : ℝ)
  change μ ≤ max h (δ * d)
  by_contra hfail
  have hμ : max h (δ * d) < μ := lt_of_not_ge hfail
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨ε, hε, hεhi⟩ := exists_between
    (lt_min hd (sub_pos.mpr hμ) : (0 : ℝ) < min d (μ - max h (δ * d)))
  have hεd : ε < d := (lt_min_iff.mp hεhi).1
  have hεgap : ε < μ - max h (δ * d) := (lt_min_iff.mp hεhi).2
  let K : ZMod q → Set ℝ := fun j => Ω (e j) ∩ Icc ε d
  let m := (∑ j : ZMod q, volume.real (K j)) / (q : ℝ)
  have htrunc : μ ≤ m + ε := by
    simpa only [μ, m, K, ZMod.card] using
      normalized_truncated_mass_lower (fun j : ZMod q => Ω (e j)) hε.le hεd.le
  have hmmax : max h (δ * d) < m := by linarith
  have hmh : h < m := (le_max_left _ _).trans_lt hmmax
  have hmδ : δ * d < m := (le_max_right _ _).trans_lt hmmax
  have hm : 0 < m := (mul_nonneg hδ hd.le).trans_lt hmδ
  have hK : ∀ j, K j ⊆ Icc ε d := fun _ _ hx => hx.2
  have hKne : ∃ j x, x ∈ K j := by
    by_contra hnone
    have hempty : ∀ j, K j = ∅ := by
      intro j
      ext x
      constructor
      · intro hx
        exact (hnone ⟨j, x, hx⟩).elim
      · simp
    have hmzero : m = 0 := by simp [m, hempty]
    linarith
  obtain ⟨j₀, x₀, hx₀⟩ := hKne
  obtain ⟨η, hη, hgap⟩ := exists_target_gap hclosed havoid
  obtain ⟨ρ, hρ, hρhi⟩ := exists_between
    (lt_min (half_pos hε) (half_pos (mul_pos hε hη)) :
      (0 : ℝ) < min (ε / 2) (ε * η / 2))
  have hρsmall : ρ < ε / 2 := (lt_min_iff.mp hρhi).1
  have hρbudget : 2 * ρ < ε * η := by
    have hh := (lt_min_iff.mp hρhi).2
    linarith
  let B : ℝ := 2 * d / m
  let R : ℝ := max (2 * q / ε)
    (max (2 * q / ρ) (max (2 / m) (2 * B ^ 2 * q / (m - h))))
  obtain ⟨N, hN, hNR, hNtarget⟩ := exists_large_nat_in_residue (e.symm ν) R
  have hNRparts : 2 * (q : ℝ) / ε < N ∧
      2 * (q : ℝ) / ρ < N ∧ 2 / m < N ∧
      2 * B ^ 2 * (q : ℝ) / (m - h) < N := by
    simpa only [R, max_lt_iff] using hNR
  have hNε : 2 * (q : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hNRparts.1
  have hNρ : 2 * (q : ℝ) < (N : ℝ) * ρ := (div_lt_iff₀ hρ).mp hNRparts.2.1
  have hNm : 2 < (N : ℝ) * m := (div_lt_iff₀ hm).mp hNRparts.2.2.1
  have hlarge : 2 * B ^ 2 * (q : ℝ) < (N : ℝ) * (m - h) :=
    (div_lt_iff₀ (sub_pos.mpr hmh)).mp hNRparts.2.2.2
  have hNRpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNd : 0 ≤ (N : ℝ) * d := mul_nonneg hNRpos.le hd.le
  let A := sampledPoints K (N : ℝ) d ρ
  have hAzero : 0 ∈ A := Finset.mem_insert_self _ _
  have hcount : (N : ℝ) * m + 1 ≤ (A.card : ℝ) := by
    exact sampled_count_lower hNRpos hNd hρ hK (by linarith) (by linarith)
  have hcard : 3 ≤ A.card := by
    have hcR : (3 : ℝ) < A.card := by linarith
    exact_mod_cast hcR.le
  have hmax : ∀ a ∈ A, (a : ℝ) ≤ (N : ℝ) * d := by
    intro a ha
    rcases (mem_sampledPoints hNd).mp ha with rfl | ha
    · simpa only [Nat.cast_zero] using hNd
    · exact ha.2.1
  have hgq : A.gcd id ∣ q :=
    sampled_gcd_dvd_modulus hNRpos hNd hρ hK hNε hNρ hx₀
  let φ : ℕ →+ G :=
    { toFun := fun a => e (a : ZMod q)
      map_zero' := by simp
      map_add' := by intro a b; simp }
  have hφN : φ N = ν := by
    change e (N : ZMod q) = ν
    rw [hNtarget, e.apply_symm_apply]
  have hpoint : ∀ a ∈ A, a ≠ 0 →
      ∃ x : ℝ, x ∈ Ω (φ a) ∧ ε ≤ x ∧ |(a : ℝ) / N - x| < ρ := by
    intro a ha hane
    rcases (mem_sampledPoints hNd).mp ha with ha0 | ⟨_, _, x, hx, hnear⟩
    · exact (hane ha0).elim
    · exact ⟨x, hx.1, hx.2.1, hnear⟩
  have hNA : N ∉ AddSubmonoid.closure (A : Set ℕ) :=
    sampled_closure_avoids Ω ν φ horigin hadd hε hρ.le hρsmall hρbudget hgap
      A N hN hφN hpoint
  have hobstruction : ¬ A.gcd id ∣ N → 1 / ((A.gcd id : ℕ) : ℝ) ≤ δ := by
    intro hgN
    obtain ⟨H, hH, hHden⟩ := exists_avoiding_subgroup_of_equiv e hgq hgN
    have hHν : ν ∉ H := by
      have he : e (N : ZMod q) = ν := hφN
      rwa [he] at hH
    rw [← hHden]
    exact hsubgroup H hHν
  exact finite_sample_contradiction hLev A q N d m h δ B hAzero hq hN hcard hgq hNA
    hd hm hcount hNm hmax hmδ hmh hterm hobstruction le_rfl hlarge

/-- The complete cyclic-family conclusion, still with the discrete theorem
explicitly parameterized so dependency audits can identify the unique input. -/
theorem cyclic_family_upper_of_discrete (hLev : DiscreteConductorBound)
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : IsAddCyclic G) (Ω : G → Set ℝ) (ν : G)
    (horigin : (0 : ℝ) ∈ Ω 0)
    (hadd : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h))
    (hclosed : IsClosed (Ω ν)) (havoid : (1 : ℝ) ∉ Ω ν)
    (d : ℝ) (hd : 0 < d) :
    (∑ g, volume.real (Ω g ∩ Icc 0 d)) / (Fintype.card G : ℝ) ≤
      max
        (sSup (Set.range fun k : ℕ =>
          (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))))
        (sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup G,
          ν ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card G : ℝ)}) * d) := by
  classical
  let : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  let e := cyclicCoordinate G hG
  have hh := family_upper_in_coordinates hLev e Ω ν horigin hadd hclosed havoid d
    (sSup (Set.range fun k : ℕ =>
      (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))))
    (sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup G,
      ν ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card G : ℝ)}))
    hd (avoiding_density_nonneg ν) (fun k hk => affine_line_le_sup d hk)
    (fun H hH => subgroup_density_le_sup ν H hH)
  rw [average_cyclicCoordinate e (fun g => volume.real (Ω g ∩ Icc 0 d))] at hh
  exact hh

end Shortcut.W8LOW.Cyc
end
end
end

section
-- from `Shortcut.W8LOW.Cyc.Lev`
@[expose] public section

open scoped Pointwise

namespace Shortcut.W8LOW.Cyc

/-- Lev's exact single-set increment theorem, derived from finite Kneser. -/
theorem lev_increment (A : Finset ℕ) (l : ℕ)
    (hl : 0 < l) (h0 : 0 ∈ A) (hlA : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hgcd : A.gcd id = 1)
    (h : ℕ) (hh : 2 ≤ h) :
    ((h - 1) • A).card + min l (h * (A.card - 2) + 1) ≤ (h • A).card := by
  classical
  let : NeZero l := ⟨by omega⟩
  let f : ℕ →+ ZMod l := Nat.castAddMonoidHom (ZMod l)
  have hgen : AddSubgroup.closure (A.image f : Set (ZMod l)) = ⊤ :=
    closure_image_zmod_eq_top hl hgcd
  have hg := increment_of_finite_quotient A f l hl h0 hlA (by simp [f]) hgen h hh
  have hcard : (A.image f).card + 1 = A.card :=
    card_image_zmod_add_one h0 hlA hl hA
  have hsub : (A.image f).card - 1 = A.card - 2 := by omega
  simpa only [ZMod.card, hsub] using hg

/-- Explicit-parameter form, with the exact argument order of the
`DiscreteConductorBound` interface used by the analytic reduction. -/
theorem lev_frobenius_parameter (A : Finset ℕ) (l k : ℕ)
    (h0 : 0 ∈ A) (hlA : l ∈ A) (hA : ∀ a ∈ A, a ≤ l)
    (hgcd : A.gcd id = 1) (hn : 3 ≤ A.card) (hk : 1 ≤ k)
    (hkl : k * (A.card - 2) + 1 ≤ l)
    (hlk : l ≤ (k + 1) * (A.card - 2) + 1)
    (T : ℕ) (hT : levConductor A.card l k ≤ T) :
    T ∈ AddSubmonoid.closure (A : Set ℕ) := by
  have hl : 0 < l := by omega
  exact mem_closure_of_lev_increment A l k hl hA (by omega) hk hkl hlk
    (lev_increment A l hl h0 hlA hA hgcd) T hT


end Shortcut.W8LOW.Cyc
end
end

section
-- from `Shortcut.W8LOW.Cyc.CyclicOrdinary`
@[expose] public section

/-!
# Unconditional cyclic ordinary upper bound

Both branches are proved: the discrete conductor theorem comes from finite
Kneser, and the continuous reduction comes from a single downward residue grid.
There is no CoreJia input, no assumed Lev theorem, and no unproved hypothesis
beyond the mathematical model assumptions explicitly shown in the theorem.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set MeasureTheory

namespace Shortcut.W8LOW.Cyc

theorem discreteConductorBound : DiscreteConductorBound :=
  lev_frobenius_parameter

/-- Ordinary 3(c), for every finite cyclic group, every target and every `d > 0`.
The target fibre's closedness suffices for the proof. -/
theorem cyclic_ordinary_upper
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : IsAddCyclic G) (Ω : G → Set ℝ) (ν : G)
    (horigin : (0 : ℝ) ∈ Ω 0)
    (hadd : ∀ g h s t, s ∈ Ω g → t ∈ Ω h → s + t ∈ Ω (g + h))
    (hclosed : IsClosed (Ω ν)) (havoid : (1 : ℝ) ∉ Ω ν)
    (d : ℝ) (hd : 0 < d) :
    (∑ g, volume.real (Ω g ∩ Icc 0 d)) / (Fintype.card G : ℝ) ≤
      max
        (sSup (Set.range fun k : ℕ =>
          (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))))
        (sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup G,
          ν ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card G : ℝ)}) * d) :=
  cyclic_family_upper_of_discrete discreteConductorBound hG Ω ν horigin hadd
    hclosed havoid d hd

end Shortcut.W8LOW.Cyc
end
end
end
