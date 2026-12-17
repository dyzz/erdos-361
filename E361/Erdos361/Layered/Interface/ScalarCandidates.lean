module

public import Erdos361.Model.Final.Models
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section


/-!
The original scalar envelope is paid by closed, globally additive ordinary
models on every original label group.  The illegal endpoint limit is used only
to compare finite-window masses, never as an admissible object.
-/


noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace CoreJia.Ordinary
open Erdos361.W0Contract Erdos361.Final

theorem mass_le_ordinarySup {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {η : Q} {Ω : Q → Set ℝ} (hΩ : TargetAdmissible Ω η)
    {d : ℝ} (hd : 0 ≤ d) : prefixMass Ω d ≤ ordinarySup η d :=
  le_csSup (ordinaryValues_bdd η hd) (Or.inr ⟨Ω, hΩ, rfl⟩)
def closedBands (a b : ℝ) : Set ℝ :=
  ⋃ n : ℕ, Icc ((n : ℝ) * a) ((n : ℝ) * b)

theorem closedBands_closed {a b : ℝ} (ha : 0 < a) : IsClosed (closedBands a b) := by
  have hloc : LocallyFinite (fun n : ℕ => Icc ((n : ℝ) * a) ((n : ℝ) * b)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ((x + 1) / a)
    refine ⟨Iio (x + 1), Iio_mem_nhds (by linarith), (Set.finite_Iio N).subset ?_⟩
    rintro n ⟨y, hy, hyx⟩
    have hn : (n : ℝ) < (x + 1) / a := (lt_div_iff₀ ha).2 (hy.1.trans_lt hyx)
    exact_mod_cast hn.trans hN
  exact hloc.isClosed_iUnion (fun _ => isClosed_Icc)

theorem closedBands_nonnegative {a b : ℝ} (ha : 0 ≤ a)
    {t : ℝ} (ht : t ∈ closedBands a b) : 0 ≤ t := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht
  exact (mul_nonneg (Nat.cast_nonneg n) ha).trans hn.1

theorem closedBands_zero (a b : ℝ) : (0 : ℝ) ∈ closedBands a b := by
  apply mem_iUnion.mpr
  exact ⟨0, by simp⟩

theorem closedBands_additive {a b s t : ℝ}
    (hs : s ∈ closedBands a b) (ht : t ∈ closedBands a b) :
    s + t ∈ closedBands a b := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hs
  obtain ⟨j, hj⟩ := mem_iUnion.mp ht
  apply mem_iUnion.mpr
  refine ⟨i + j, ?_⟩
  simp only [mem_Icc, Nat.cast_add, add_mul]
  exact ⟨add_le_add hi.1 hj.1, add_le_add hi.2 hj.2⟩

theorem closedBands_avoids (k : ℕ) {a b : ℝ}
    (ha : 1 / ((k : ℝ) + 2) < a) (hb : b < 1 / ((k : ℝ) + 1))
    (hab : a ≤ b) : (1 : ℝ) ∉ closedBands a b := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hk2 : 0 < (k : ℝ) + 2 := by positivity
  have ha0 : 0 < a := (one_div_pos.mpr hk2).trans ha
  have hb0 : 0 ≤ b := ha0.le.trans hab
  intro ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht
  by_cases hnk : n ≤ k + 1
  · have hnr : (n : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hnk
    have hprod : ((k : ℝ) + 1) * b < 1 := by
      have := (lt_div_iff₀ hk1).mp hb
      nlinarith
    have := mul_le_mul_of_nonneg_right hnr hb0
    linarith [hn.2]
  · have hnr : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show k + 2 ≤ n by omega)
    have hprod : 1 < ((k : ℝ) + 2) * a := by
      have := (div_lt_iff₀ hk2).mp ha
      nlinarith
    have := mul_le_mul_of_nonneg_right hnr ha0.le
    linarith [hn.1]

theorem closedBands_admissible {Q : Type*} [AddCommGroup Q] (η : Q)
    (k : ℕ) {a b : ℝ}
    (ha : 1 / ((k : ℝ) + 2) < a) (hb : b < 1 / ((k : ℝ) + 1))
    (hab : a ≤ b) : TargetAdmissible (fun _ : Q => closedBands a b) η where
  nonnegative := fun _ _ ht => closedBands_nonnegative
    ((by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)).trans ha).le ht
  closed := fun _ => closedBands_closed
    ((by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)).trans ha)
  origin := closedBands_zero a b
  additive := fun _ _ _ _ hs ht => closedBands_additive hs ht
  avoids := closedBands_avoids k ha hb hab

theorem prefixMass_const {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (A : Set ℝ) (d : ℝ) : prefixMass (fun _ : Q => A) d = intervalMass A d := by
  have hc : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [prefixMass, hc]

def openBands (a b : ℝ) : Set ℝ :=
  ⋃ n : ℕ, Ioo (((n : ℝ) + 1) * a) (((n : ℝ) + 1) * b)

def trimDelta (a b : ℝ) (N : ℕ) : ℝ := (b - a) / ((N : ℝ) + 3)

def trimmedBands (a b : ℝ) (N : ℕ) : Set ℝ :=
  closedBands (a + trimDelta a b N) (b - trimDelta a b N)

theorem trimDelta_positive {a b : ℝ} (hab : a < b) (N : ℕ) :
    0 < trimDelta a b N := by unfold trimDelta; positivity

theorem trimDelta_antitone {a b : ℝ} (hab : a < b) : Antitone (trimDelta a b) := by
  intro N M hNM
  unfold trimDelta
  exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity)
    (by exact_mod_cast (show N + 3 ≤ M + 3 by omega))

theorem trimmed_endpoints_order {a b : ℝ} (hab : a < b) (N : ℕ) :
    a + trimDelta a b N ≤ b - trimDelta a b N := by
  have hδ : trimDelta a b N ≤ (b - a) / 3 := by
    unfold trimDelta
    exact div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by norm_num)
      (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  linarith

theorem trimmedBands_monotone {a b : ℝ} (hab : a < b) : Monotone (trimmedBands a b) := by
  intro N M hNM t ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp ht
  have hδ := trimDelta_antitone hab hNM
  apply mem_iUnion.mpr
  refine ⟨n, ?_⟩
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  constructor <;> nlinarith [hn.1, hn.2]

theorem tendsto_trimDelta (a b : ℝ) : Tendsto (trimDelta a b) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp (tendsto_add_atTop_nat 3)
  change Tendsto (fun N : ℕ => (b - a) / ((N : ℝ) + 3)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h

theorem iUnion_trimmedBands {a b : ℝ} (hab : a < b) :
    (⋃ N : ℕ, trimmedBands a b N) = {0} ∪ openBands a b := by
  ext t
  constructor
  · intro ht
    obtain ⟨N, hN⟩ := mem_iUnion.mp ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp hN
    by_cases hn0 : n = 0
    · subst n
      left
      simp only [Nat.cast_zero, zero_mul, mem_Icc] at hn
      exact le_antisymm hn.2 hn.1
    · right
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      have hδ := trimDelta_positive hab N
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      simp only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] at hn
      constructor <;> nlinarith [hn.1, hn.2]
  · rintro (ht | ht)
    · apply mem_iUnion.mpr
      refine ⟨0, ?_⟩
      rw [mem_singleton_iff] at ht
      subst t
      exact closedBands_zero _ _
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ht
      let n : ℝ := (j : ℝ) + 1
      have hn : 0 < n := by dsimp [n]; positivity
      have hgap : 0 < min ((t - n * a) / n) ((n * b - t) / n) := by
        exact lt_min (div_pos (sub_pos.mpr hj.1) hn) (div_pos (sub_pos.mpr hj.2) hn)
      obtain ⟨N, hN⟩ := ((tendsto_trimDelta a b).eventually_lt_const hgap).exists
      have hN1 : trimDelta a b N * n < t - n * a :=
        (lt_div_iff₀ hn).mp (hN.trans_le (min_le_left _ _))
      have hN2 : trimDelta a b N * n < n * b - t :=
        (lt_div_iff₀ hn).mp (hN.trans_le (min_le_right _ _))
      apply mem_iUnion.mpr
      refine ⟨N, mem_iUnion.mpr ⟨j + 1, ?_⟩⟩
      simp only [Nat.cast_add, Nat.cast_one]
      change n * (a + trimDelta a b N) ≤ t ∧ t ≤ n * (b - trimDelta a b N)
      constructor <;> nlinarith

theorem tendsto_trimmed_mass {a b : ℝ} (hab : a < b) (d : ℝ) :
    Tendsto (fun N => intervalMass (trimmedBands a b N) d) atTop
      (𝓝 (intervalMass (openBands a b) d)) := by
  let A : ℕ → Set ℝ := fun N => trimmedBands a b N ∩ Icc 0 d
  have hmono : Monotone A := fun N M hNM =>
    inter_subset_inter_left _ (trimmedBands_monotone hab hNM)
  have hunion : (⋃ N, A N) = ({0} ∪ openBands a b) ∩ Icc 0 d := by
    rw [show (⋃ N, A N) = (⋃ N, trimmedBands a b N) ∩ Icc 0 d from
      (iUnion_inter (Icc 0 d) (trimmedBands a b)).symm]
    rw [iUnion_trimmedBands hab]
  have hmeasure : volume (⋃ N, A N) = volume (openBands a b ∩ Icc 0 d) := by
    rw [hunion]
    apply measure_congr
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
    simp [ht]
  have hfin : volume (⋃ N, A N) ≠ ⊤ := by
    rw [hmeasure]
    exact (Erdos361.W0Foundations.intervalMass_lt_top _ _).ne
  have hlim := (ENNReal.tendsto_toReal hfin).comp (tendsto_measure_iUnion_atTop hmono)
  simpa only [Function.comp_def, A, hmeasure, intervalMass] using hlim

theorem gamma_mass_le_ordinarySup {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (η : Q) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    intervalMass (gamma k) d ≤ ordinarySup η d := by
  let a : ℝ := 1 / ((k : ℝ) + 2)
  let b : ℝ := 1 / ((k : ℝ) + 1)
  have hab : a < b := by
    dsimp [a, b]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hgamma : openBands a b = gamma k := by
    unfold openBands gamma
    simp only [a, b, mul_one_div]
  have hbound (N : ℕ) : intervalMass (trimmedBands a b N) d ≤ ordinarySup η d := by
    rw [← prefixMass_const (Q := Q) (trimmedBands a b N) d]
    apply mass_le_ordinarySup _ hd
    apply closedBands_admissible η k
    · change a < a + trimDelta a b N
      linarith [trimDelta_positive hab N]
    · change b - trimDelta a b N < b
      linarith [trimDelta_positive hab N]
    · exact trimmed_endpoints_order hab N
  have hlim := le_of_tendsto (tendsto_trimmed_mass hab d) (Filter.Eventually.of_forall hbound)
  simpa only [hgamma] using hlim

/-- The original scalar envelope is available on every actual original group
and target, through genuine closed ordinary outputs. No scalar upper bound or
global cyclic upper theorem is assumed. -/
theorem envelope_le_ordinarySup {Q : Type*} [Fintype Q] [AddCommGroup Q]
    (η : Q) {d : ℝ} (hd : 0 ≤ d) : envelope d ≤ ordinarySup η d := by
  apply csSup_le (s := Set.range (fun k : ℕ => intervalMass (gamma k) d))
    ⟨intervalMass (gamma 0) d, 0, rfl⟩
  rintro x ⟨k, rfl⟩
  exact gamma_mass_le_ordinarySup η k hd


end CoreJia.Ordinary
