module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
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
public import W0Lean.Contract

@[expose] public section


/-!
# W0 contract foundations (milestone M0)

Fully proved elementary properties of the definitions in `W0Lean.Contract`:
finiteness, monotonicity and the 1-Lipschitz bound for `intervalMass`, the
position of `gamma k` on the positive half-line, monotonicity / Lipschitz /
boundedness / vanishing at `0` for `envelope`, the elementary properties of
`prefixMass`, and two general upper bounds for the mass of `gamma k` inside
`[0, d]` (a band-sum bound and its truncated variant), from which the
quadratic tail bound
`intervalMass (gamma k) d ≤ d²/2 + (d²+d)/(2*(k+1))` is derived.

Nothing here assumes the target `W0`; there is no `sorry` and no new axiom.

Index convention (inherited from `Contract.lean`): the Lean index `k` of
`gamma k` represents the paper's `Γ_{k+1}`; the union variable `j : ℕ`
represents the paper's `j + 1 ≥ 1`.
-/

noncomputable section

open MeasureTheory Set

namespace Erdos361.W0Foundations

open Erdos361.W0Contract (gamma intervalMass envelope prefixMass)

/-! ### `intervalMass` -/

theorem intervalMass_nonneg (A : Set ℝ) (d : ℝ) : 0 ≤ intervalMass A d :=
  ENNReal.toReal_nonneg

/-- For `d ≤ 0` the truncated fiber is contained in `{0}`, hence null. -/
theorem intervalMass_nonpos (A : Set ℝ) {d : ℝ} (hd : d ≤ 0) : intervalMass A d = 0 := by
  have h : volume (A ∩ Set.Icc 0 d) ≤ volume (Set.Icc 0 d) :=
    measure_mono Set.inter_subset_right
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero.mpr hd] at h
  rw [Erdos361.W0Contract.intervalMass, le_antisymm h zero_le, ENNReal.toReal_zero]

/-- The truncated fiber has measure at most `d` (for `d ≥ 0`). -/
theorem intervalMass_le_self (A : Set ℝ) {d : ℝ} (hd : 0 ≤ d) : intervalMass A d ≤ d := by
  have h : volume (A ∩ Set.Icc 0 d) ≤ volume (Set.Icc 0 d) :=
    measure_mono Set.inter_subset_right
  rw [Real.volume_Icc, sub_zero] at h
  rw [Erdos361.W0Contract.intervalMass]
  refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top h) ?_
  rw [ENNReal.toReal_ofReal hd]

/-- Finiteness: the truncated fiber has finite measure, for every `d`. -/
theorem intervalMass_lt_top (A : Set ℝ) (d : ℝ) : volume (A ∩ Set.Icc 0 d) < ⊤ := by
  rcases le_or_gt 0 d with hd | hd
  · exact ((measure_mono (Set.inter_subset_right :
      A ∩ Set.Icc 0 d ⊆ Set.Icc 0 d)).trans_eq (Real.volume_Icc)).trans_lt
      ENNReal.ofReal_lt_top
  · have hE : A ∩ Set.Icc 0 d = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun t ht => ?_
      have h1 : (0 : ℝ) ≤ t := ht.2.1
      have h2 : t ≤ d := ht.2.2
      linarith only [h1, h2, hd]
    rw [hE, measure_empty]
    exact ENNReal.zero_lt_top

theorem intervalMass_mono (A : Set ℝ) {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) :
    intervalMass A d₁ ≤ intervalMass A d₂ := by
  have hvol : volume (A ∩ Set.Icc 0 d₁) ≤ volume (A ∩ Set.Icc 0 d₂) := by
    refine measure_mono ?_
    rintro t ⟨hA, ht1, ht2⟩
    exact ⟨hA, ht1, ht2.trans h⟩
  exact ENNReal.toReal_mono (intervalMass_lt_top A d₂).ne hvol

/-- 1-Lipschitz: growing the window by `δ` adds at most `δ` of measure. -/
theorem intervalMass_lipschitz (A : Set ℝ) {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) :
    intervalMass A d₂ ≤ intervalMass A d₁ + (d₂ - d₁) := by
  have hsub : A ∩ Set.Icc 0 d₂ ⊆ (A ∩ Set.Icc 0 d₁) ∪ Set.Ioc d₁ d₂ := by
    rintro t ⟨hA, ht1, ht2⟩
    rcases le_or_gt t d₁ with ht | ht
    · exact Or.inl ⟨hA, ht1, ht⟩
    · exact Or.inr ⟨ht, ht2⟩
  have hAfin : volume (A ∩ Set.Icc 0 d₁) < ⊤ := intervalMass_lt_top A d₁
  have hBfin : volume (Set.Ioc d₁ d₂) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hABfin : volume (A ∩ Set.Icc 0 d₁) + volume (Set.Ioc d₁ d₂) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hAfin, hBfin⟩
  calc intervalMass A d₂
      = (volume (A ∩ Set.Icc 0 d₂)).toReal := rfl
    _ ≤ (volume (A ∩ Set.Icc 0 d₁) + volume (Set.Ioc d₁ d₂)).toReal :=
        ENNReal.toReal_mono hABfin.ne ((measure_mono hsub).trans (measure_union_le _ _))
    _ = intervalMass A d₁ + (d₂ - d₁) := by
        rw [Erdos361.W0Contract.intervalMass, ENNReal.toReal_add hAfin.ne hBfin.ne,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [h] : 0 ≤ d₂ - d₁)]

/-! ### `gamma` -/



/-- The `j`-th band of `gamma k` is `Ioo ((j+1)/(k+2)) ((j+1)/(k+1))` and has
Lebesgue measure `(j+1)/((k+1)(k+2))`. -/
theorem gamma_band_length (k j : ℕ) :
    volume (Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1)))
      = ENNReal.ofReal (((j : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  rw [Real.volume_Ioo]
  have h : ((j : ℝ) + 1) / ((k : ℝ) + 1) - ((j : ℝ) + 1) / ((k : ℝ) + 2)
      = ((j : ℝ) + 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    field_simp
    ring
  rw [h]

lemma sum_range_succ_one (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Helper: to bound every band from index `j0` onwards, it suffices to check
the first one (the band starts move to the right as `j` grows). -/
lemma hj0_of_le {k j0 : ℕ} {d : ℝ} (h : d ≤ ((j0 : ℝ) + 1) / ((k : ℝ) + 2)) :
    ∀ j : ℕ, j0 ≤ j → d ≤ (j + 1 : ℝ) / ((k : ℝ) + 2) := by
  intro j hj
  have hcast : ((j0 : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
    have : (j0 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith only [this]
  calc d ≤ ((j0 : ℝ) + 1) / ((k : ℝ) + 2) := h
    _ ≤ ((j : ℝ) + 1) / ((k : ℝ) + 2) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          (mul_le_mul_of_nonneg_right hcast (by positivity))

/-! ### Two general band-sum bounds -/

/-- **Band-sum bound.** If every band of `gamma k` with index `≥ j0` starts at
or beyond `d`, then the mass of `gamma k` inside `[0, d]` is at most the total
length of the first `j0` bands. -/
theorem intervalMass_gamma_le_sum (k j0 : ℕ) {d : ℝ}
    (hj0 : ∀ j : ℕ, j0 ≤ j → d ≤ (j + 1 : ℝ) / ((k : ℝ) + 2)) :
    intervalMass (gamma k) d ≤
      (∑ j ∈ Finset.range j0, ((j : ℝ) + 1)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hsub : gamma k ∩ Set.Icc 0 d ⊆
      ⋃ j ∈ Finset.range j0,
        Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1)) := by
    rintro t ⟨htg, ht01, ht02⟩
    simp only [gamma, Set.mem_iUnion, Set.mem_Ioo] at htg
    obtain ⟨j, haj, hbj⟩ := htg
    have hlt : j < j0 := by
      by_contra hcon
      push Not at hcon
      have hge := hj0 j hcon
      linarith only [haj, hge, ht02]
    exact Set.mem_biUnion (Finset.mem_range.mpr hlt) ⟨haj, hbj⟩
  have hbound : volume (gamma k ∩ Set.Icc 0 d)
      ≤ ∑ j ∈ Finset.range j0,
        volume (Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1))) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hsum : (∑ j ∈ Finset.range j0,
      volume (Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1))))
      = ENNReal.ofReal ((∑ j ∈ Finset.range j0, ((j : ℝ) + 1))
          / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    rw [Finset.sum_congr rfl fun j _ => gamma_band_length k j,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.sum_div]
  have hkey : volume (gamma k ∩ Set.Icc 0 d)
      ≤ ENNReal.ofReal ((∑ j ∈ Finset.range j0, ((j : ℝ) + 1))
          / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := hbound.trans_eq hsum
  calc intervalMass (gamma k) d
      = (volume (gamma k ∩ Set.Icc 0 d)).toReal := rfl
    _ ≤ (ENNReal.ofReal ((∑ j ∈ Finset.range j0, ((j : ℝ) + 1))
          / (((k : ℝ) + 1) * ((k : ℝ) + 2)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hkey
    _ = (∑ j ∈ Finset.range j0, ((j : ℝ) + 1)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
        ENNReal.toReal_ofReal
          (div_nonneg (Finset.sum_nonneg fun j _ => by positivity) (by positivity))

/-- **Truncated band-sum bound.** If band `j0 - 1` starts before `d` and every
band of index `≥ j0` starts at or beyond `d`, then the mass of `gamma k`
inside `[0, d]` is at most the total length of the first `j0 - 1` bands plus
the truncated piece of band `j0 - 1`. -/
theorem intervalMass_gamma_le_sum_trunc (k : ℕ) {j0 : ℕ} (hj0pos : 1 ≤ j0) {d : ℝ}
    (hj0 : ∀ j : ℕ, j0 ≤ j → d ≤ (j + 1 : ℝ) / ((k : ℝ) + 2))
    (hlast : (j0 : ℝ) / ((k : ℝ) + 2) < d) :
    intervalMass (gamma k) d ≤
      (∑ j ∈ Finset.range (j0 - 1), ((j : ℝ) + 1)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
        + (d - (j0 : ℝ) / ((k : ℝ) + 2)) := by
  have hsub : gamma k ∩ Set.Icc 0 d ⊆
      (⋃ j ∈ Finset.range (j0 - 1),
        Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1)))
        ∪ Set.Ioc ((j0 : ℝ) / ((k : ℝ) + 2)) d := by
    rintro t ⟨htg, ht01, ht02⟩
    simp only [gamma, Set.mem_iUnion, Set.mem_Ioo] at htg
    obtain ⟨j, haj, hbj⟩ := htg
    have hlt : j < j0 := by
      by_contra hcon
      push Not at hcon
      have hge := hj0 j hcon
      linarith only [haj, hge, ht02]
    by_cases hcase : j < j0 - 1
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hcase) ⟨haj, hbj⟩)
    · have heq : j = j0 - 1 := by omega
      subst heq
      have hnat : (j0 - 1 : ℕ) + 1 = j0 := by omega
      have hle : (j0 : ℝ) ≤ ((j0 - 1 : ℕ) : ℝ) + 1 := by
        rw [← Nat.cast_add_one, hnat]
      have hdivle : (j0 : ℝ) / ((k : ℝ) + 2)
          ≤ (((j0 - 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 2) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          (mul_le_mul_of_nonneg_right hle (by positivity))
      have hlow : (j0 : ℝ) / ((k : ℝ) + 2) < t := by linarith only [haj, hdivle]
      exact Or.inr (Set.mem_Ioc.mpr ⟨hlow, ht02⟩)
  have hbound : volume (gamma k ∩ Set.Icc 0 d)
      ≤ (∑ j ∈ Finset.range (j0 - 1),
          volume (Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1))))
        + volume (Set.Ioc ((j0 : ℝ) / ((k : ℝ) + 2)) d) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_biUnion_finset_le _ _) le_rfl))
  have hsum : (∑ j ∈ Finset.range (j0 - 1),
      volume (Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1))))
      = ENNReal.ofReal ((∑ j ∈ Finset.range (j0 - 1), ((j : ℝ) + 1))
          / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    rw [Finset.sum_congr rfl fun j _ => gamma_band_length k j,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.sum_div]
  have hBval : volume (Set.Ioc ((j0 : ℝ) / ((k : ℝ) + 2)) d)
      = ENNReal.ofReal (d - (j0 : ℝ) / ((k : ℝ) + 2)) := Real.volume_Ioc
  have hAne : (∑ j ∈ Finset.range (j0 - 1),
      volume (Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1)))) < ⊤ := by
    rw [hsum]
    exact ENNReal.ofReal_lt_top
  have hBne : volume (Set.Ioc ((j0 : ℝ) / ((k : ℝ) + 2)) d) < ⊤ := by
    rw [hBval]
    exact ENNReal.ofReal_lt_top
  have hABfin : (∑ j ∈ Finset.range (j0 - 1),
      volume (Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1))))
      + volume (Set.Ioc ((j0 : ℝ) / ((k : ℝ) + 2)) d) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hAne, hBne⟩
  calc intervalMass (gamma k) d
      = (volume (gamma k ∩ Set.Icc 0 d)).toReal := rfl
    _ ≤ ((∑ j ∈ Finset.range (j0 - 1),
          volume (Set.Ioo ((j + 1 : ℝ) / ((k : ℝ) + 2)) ((j + 1 : ℝ) / ((k : ℝ) + 1))))
        + volume (Set.Ioc ((j0 : ℝ) / ((k : ℝ) + 2)) d)).toReal :=
        ENNReal.toReal_mono hABfin.ne hbound
    _ = (∑ j ∈ Finset.range (j0 - 1), ((j : ℝ) + 1)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
          + (d - (j0 : ℝ) / ((k : ℝ) + 2)) := by
        rw [ENNReal.toReal_add hAne.ne hBne.ne, hsum, hBval,
          ENNReal.toReal_ofReal
            (div_nonneg (Finset.sum_nonneg fun j _ => by positivity) (by positivity)),
          ENNReal.toReal_ofReal (by linarith only [hlast])]

/-! ### Quadratic tail bound -/

/-- The quadratic tail bound: `|Γ_{k+1} ∩ [0,d]| ≤ d²/2 + (d²+d)/(2(k+1))` for
all `k` and `0 ≤ d` (Lean index; the paper's index is `k+1`). -/
theorem intervalMass_gamma_le_quadratic (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    intervalMass (gamma k) d ≤ d * d / 2 + (d * d + d) / (2 * ((k : ℝ) + 1)) := by
  classical
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hex : ∃ j : ℕ, d ≤ (j + 1 : ℝ) / ((k : ℝ) + 2) := by
    refine ⟨Nat.ceil (d * ((k : ℝ) + 2)), ?_⟩
    have h1 : d * ((k : ℝ) + 2) ≤ (Nat.ceil (d * ((k : ℝ) + 2)) : ℝ) := Nat.le_ceil _
    rw [le_div_iff₀ h2]
    linarith only [h1]
  set j0 := Nat.find hex with hj0def
  have hspec : d ≤ ((j0 : ℝ) + 1) / ((k : ℝ) + 2) := Nat.find_spec hex
  have hmon : ∀ j : ℕ, j0 ≤ j → d ≤ (j + 1 : ℝ) / ((k : ℝ) + 2) := by
    intro j hj
    have hcast : ((j0 : ℝ) + 1) ≤ ((j : ℝ) + 1) := by
      have : (j0 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      linarith only [this]
    have h2p : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
    have hm : ((j0 : ℝ) + 1) * ((k : ℝ) + 2) ≤ ((j : ℝ) + 1) * ((k : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hcast h2p
    have hle : ((j0 : ℝ) + 1) / ((k : ℝ) + 2) ≤ ((j : ℝ) + 1) / ((k : ℝ) + 2) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr hm
    linarith only [hle, hspec]
  have hj0le : (j0 : ℝ) ≤ d * ((k : ℝ) + 2) := by
    rcases Nat.eq_zero_or_pos j0 with h0 | h0
    · rw [h0, Nat.cast_zero]
      positivity
    · have hlt := Nat.find_min hex (m := j0 - 1) (by omega)
      have hcast1 : (j0 : ℝ) = ((j0 - 1 : ℕ) : ℝ) + 1 := by
        rw [← Nat.cast_add_one, show ((j0 - 1 : ℕ) + 1 : ℕ) = j0 from by omega]
      have h1 : (j0 : ℝ) / ((k : ℝ) + 2) < d := by
        rw [hcast1]
        exact lt_of_not_ge hlt
      rw [div_lt_iff₀ h2] at h1
      linarith only [h1]
  have hkey : (j0 : ℝ) * (j0 + 1) ≤ (d * d * ((k : ℝ) + 2) + d) * ((k : ℝ) + 2) := by
    have hA : (j0 : ℝ) ≤ d * ((k : ℝ) + 2) := hj0le
    have h0 : (0 : ℝ) ≤ (j0 : ℝ) := Nat.cast_nonneg _
    have hd0 : (0 : ℝ) ≤ d := hd
    nlinarith only [mul_nonneg (by linarith only [hj0le] : (0 : ℝ) ≤ d * ((k : ℝ) + 2) - (j0 : ℝ))
      (by linarith only [hj0le] : (0 : ℝ) ≤ d * ((k : ℝ) + 2) + 1 + (j0 : ℝ)), hj0le]
  refine le_trans (intervalMass_gamma_le_sum k j0 hmon) ?_
  rw [sum_range_succ_one]
  have hR : d * d / 2 + (d * d + d) / (2 * ((k : ℝ) + 1))
      = (d * d * ((k : ℝ) + 2) + d) / (2 * ((k : ℝ) + 1)) := by
    field_simp
    ring
  rw [hR]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  have h2k : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hscale := mul_le_mul_of_nonneg_right hkey h2k
  nlinarith only [hscale, hscale]

/-! ### `envelope` -/

/-- The envelope family is bounded above by `d` for `d ≥ 0`. -/
theorem envelope_bddAbove (d : ℝ) (hd : 0 ≤ d) :
    BddAbove (Set.range fun k : ℕ => intervalMass (gamma k) d) :=
  ⟨d, by rintro y ⟨k, rfl⟩; exact intervalMass_le_self (gamma k) hd⟩

theorem envelope_of_nonpos {d : ℝ} (hd : d ≤ 0) : envelope d = 0 := by
  have hf : ∀ k : ℕ, intervalMass (gamma k) d = 0 := fun k => intervalMass_nonpos (gamma k) hd
  have hmem : (0 : ℝ) ∈ Set.range (fun k : ℕ => intervalMass (gamma k) d) := ⟨0, hf 0⟩
  have hbdd : BddAbove (Set.range fun k : ℕ => intervalMass (gamma k) d) :=
    ⟨0, fun y hy => by
      obtain ⟨k, rfl⟩ := hy
      show intervalMass (gamma k) d ≤ 0
      rw [hf k]⟩
  refine le_antisymm (csSup_le ⟨0, hmem⟩ fun y hy => ?_) (le_csSup hbdd hmem)
  obtain ⟨k, rfl⟩ := hy
  show intervalMass (gamma k) d ≤ 0
  rw [hf k]

theorem envelope_nonneg (d : ℝ) : 0 ≤ envelope d := by
  by_cases hd : 0 ≤ d
  · exact (intervalMass_nonneg (gamma 0) d).trans
      (le_csSup (envelope_bddAbove d hd) ⟨0, rfl⟩)
  · rw [envelope_of_nonpos (le_of_not_ge hd)]


theorem envelope_mono {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) : envelope d₁ ≤ envelope d₂ := by
  by_cases hd₁ : 0 ≤ d₁
  · have hbdd := envelope_bddAbove d₂ (hd₁.trans h)
    refine csSup_le (Set.range_nonempty _) fun y hy => ?_
    obtain ⟨k, rfl⟩ := hy
    exact (intervalMass_mono (gamma k) h).trans (le_csSup hbdd ⟨k, rfl⟩)
  · rw [envelope_of_nonpos (le_of_not_ge hd₁)]
    exact envelope_nonneg d₂



/-! ### `prefixMass` -/

/-- A finite abelian group is nonempty, so the normalizing cardinality is positive. -/
theorem card_pos' {Q : Type*} [Fintype Q] [AddCommGroup Q] : (0 : ℝ) < Fintype.card Q := by
  have hne : Nonempty Q := ⟨0⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem prefixMass_nonneg {Q : Type*} [Fintype Q] [AddCommGroup Q] (Ω : Q → Set ℝ) (d : ℝ) :
    0 ≤ prefixMass Ω d := by
  rw [Erdos361.W0Contract.prefixMass]
  exact div_nonneg (Finset.sum_nonneg fun g _ => intervalMass_nonneg (Ω g) d)
    (le_of_lt card_pos')

theorem prefixMass_le {Q : Type*} [Fintype Q] [AddCommGroup Q] (Ω : Q → Set ℝ) {d : ℝ}
    (hd : 0 ≤ d) : prefixMass Ω d ≤ d := by
  rw [Erdos361.W0Contract.prefixMass]
  have hcard : (0 : ℝ) < Fintype.card Q := card_pos'
  have hsum : (∑ g : Q, intervalMass (Ω g) d) ≤ (Fintype.card Q : ℝ) * d := by
    have h1 := Finset.sum_le_sum (fun (g : Q) (_ : g ∈ Finset.univ) =>
      intervalMass_le_self (Ω g) hd)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  rw [div_le_iff₀ hcard, mul_comm d (Fintype.card Q : ℝ)]
  exact hsum

theorem prefixMass_mono {Q : Type*} [Fintype Q] [AddCommGroup Q] (Ω : Q → Set ℝ) {d₁ d₂ : ℝ}
    (h : d₁ ≤ d₂) : prefixMass Ω d₁ ≤ prefixMass Ω d₂ := by
  by_cases hd : 0 ≤ d₁
  · rw [Erdos361.W0Contract.prefixMass, Erdos361.W0Contract.prefixMass]
    have hcard : (0 : ℝ) < Fintype.card Q := card_pos'
    refine (div_le_div_iff₀ hcard hcard).mpr ?_
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun g _ => intervalMass_mono (Ω g) h) (le_of_lt hcard)
  · have h₀ : ∀ g : Q, intervalMass (Ω g) d₁ = 0 := fun g =>
      intervalMass_nonpos (Ω g) (le_of_not_ge hd)
    rw [Erdos361.W0Contract.prefixMass]
    simp only [h₀, Finset.sum_const_zero, zero_div]
    exact prefixMass_nonneg Ω d₂

/-- The normalized prefix mass is 1-Lipschitz as well. -/
theorem prefixMass_lipschitz {Q : Type*} [Fintype Q] [AddCommGroup Q] (Ω : Q → Set ℝ)
    {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) :
    prefixMass Ω d₂ ≤ prefixMass Ω d₁ + (d₂ - d₁) := by
  by_cases hd : 0 ≤ d₁
  · have hcard : (0 : ℝ) < Fintype.card Q := card_pos'
    have hsum : (∑ g : Q, intervalMass (Ω g) d₂)
        ≤ (∑ g : Q, intervalMass (Ω g) d₁) + (Fintype.card Q : ℝ) * (d₂ - d₁) := by
      refine le_trans (Finset.sum_le_sum fun g _ => intervalMass_lipschitz (Ω g) h) ?_
      rw [Finset.sum_add_distrib]
      have hδ : (∑ _g : Q, (d₂ - d₁)) = (Fintype.card Q : ℝ) * (d₂ - d₁) := by
        simp [Finset.sum_const]
        ring
      linarith only [hδ]
    show (∑ g : Q, intervalMass (Ω g) d₂) / (Fintype.card Q : ℝ)
        ≤ (∑ g : Q, intervalMass (Ω g) d₁) / (Fintype.card Q : ℝ) + (d₂ - d₁)
    have hdiv : ((∑ g : Q, intervalMass (Ω g) d₁) + (Fintype.card Q : ℝ) * (d₂ - d₁))
          / (Fintype.card Q : ℝ)
        = (∑ g : Q, intervalMass (Ω g) d₁) / (Fintype.card Q : ℝ) + (d₂ - d₁) := by
      field_simp
    refine le_trans (div_le_div_iff₀ hcard hcard |>.mpr
      (mul_le_mul_of_nonneg_right hsum (le_of_lt hcard))) ?_
    rw [hdiv]
  · have hd1le : d₁ ≤ 0 := le_of_not_ge hd
    have h₁0 : prefixMass Ω d₁ = 0 := by
      rw [Erdos361.W0Contract.prefixMass]
      have h₀ : ∀ g : Q, intervalMass (Ω g) d₁ = 0 := fun g => intervalMass_nonpos (Ω g) hd1le
      simp only [h₀, Finset.sum_const_zero, zero_div]
    rw [h₁0, zero_add]
    rcases le_or_gt 0 d₂ with hd2 | hd2
    · have h₂ : prefixMass Ω d₂ ≤ d₂ := prefixMass_le Ω hd2
      linarith only [hd, h₂]
    · have h₂ : prefixMass Ω d₂ ≤ 0 := by
        rw [Erdos361.W0Contract.prefixMass]
        have h₀₂ : ∀ g : Q, intervalMass (Ω g) d₂ = 0 := fun g =>
          intervalMass_nonpos (Ω g) (le_of_lt hd2)
        simp only [h₀₂, Finset.sum_const_zero, zero_div]
        exact le_rfl
      linarith only [h, h₂]

end Erdos361.W0Foundations
