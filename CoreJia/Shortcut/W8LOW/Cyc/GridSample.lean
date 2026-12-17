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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort

@[expose] public section


@[expose] public section

/-!
# Direct finite grids for the cyclic ordinary upper bound

The fibres need not be compact, measurable, or finite unions of intervals.
Rounding a point of a fibre down in its residue class gives a finite grid cover.
Measure subadditivity then gives an exact lower bound for the number of samples.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal

namespace Shortcut.W8LOW.Cyc

/-- Downward rounding in an integer residue class. -/
def lowerResiduePoint (N x : ℝ) (q j : ℤ) : ℤ :=
  j + q * ⌊(N * x - j) / q⌋

theorem lowerResiduePoint_spec {N x : ℝ} {q j : ℤ} (hq : 0 < q) :
    (lowerResiduePoint N x q j : ℝ) ≤ N * x ∧
    N * x < (lowerResiduePoint N x q j : ℝ) + q ∧
    lowerResiduePoint N x q j % q = j % q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hf := Int.floor_le ((N * x - j) / q)
  have hfc := Int.lt_floor_add_one ((N * x - j) / q)
  have hm := (le_div_iff₀ hqR).mp hf
  have hmc := (div_lt_iff₀ hqR).mp hfc
  constructor
  · dsimp [lowerResiduePoint]
    push_cast
    nlinarith
  constructor
  · dsimp [lowerResiduePoint]
    push_cast
    nlinarith
  · simp [lowerResiduePoint]

/-- If the scaled point lies beyond `q`, its downward rounding is a positive
natural number with the required `ZMod q` label. -/
theorem exists_lower_grid_nat {q : ℕ} [NeZero q] {N x : ℝ}
    (j : ZMod q) (hNx : (q : ℝ) < N * x) :
    ∃ a : ℕ, 0 < a ∧ (a : ZMod q) = j ∧
      (a : ℝ) ≤ N * x ∧ N * x < (a : ℝ) + q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let z : ℤ := lowerResiduePoint N x q j.val
  obtain ⟨hlo, hhi, _⟩ := lowerResiduePoint_spec
    (N := N) (x := x) (q := (q : ℤ)) (j := (j.val : ℤ)) (by exact_mod_cast hq)
  have hzR : (0 : ℝ) < z := by
    dsimp [z]
    push_cast at hhi
    linarith
  have hz : (0 : ℤ) < z := by exact_mod_cast hzR
  have hzcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz.le
  have hzRcast : ((z.toNat : ℕ) : ℝ) = z := by exact_mod_cast hzcast
  refine ⟨z.toNat, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hzRcast ▸ hzR
  · have hzlabel : (z : ZMod q) = j := by
      dsimp [z, lowerResiduePoint]
      simp
    have hcast := congrArg (fun v : ℤ => (v : ZMod q)) hzcast
    simpa only [Int.cast_natCast] using hcast.trans hzlabel
  · rw [hzRcast]
    exact hlo
  · rw [hzRcast]
    exact hhi

/-- Positive sampling points; the bound makes the set finite. -/
def positiveSampledPoints {q : ℕ} (K : ZMod q → Set ℝ) (N d ρ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊N * d⌋₊ + 1)).filter
    (fun a => 0 < a ∧ ∃ x ∈ K (a : ZMod q), |(a : ℝ) / N - x| < ρ)

/-- The zero needed by the discrete Frobenius theorem is adjoined separately. -/
def sampledPoints {q : ℕ} (K : ZMod q → Set ℝ) (N d ρ : ℝ) : Finset ℕ :=
  insert 0 (positiveSampledPoints K N d ρ)

theorem mem_positiveSampledPoints {q : ℕ} {K : ZMod q → Set ℝ}
    {N d ρ : ℝ} {a : ℕ} (hNd : 0 ≤ N * d) :
    a ∈ positiveSampledPoints K N d ρ ↔
      0 < a ∧ (a : ℝ) ≤ N * d ∧
        ∃ x ∈ K (a : ZMod q), |(a : ℝ) / N - x| < ρ := by
  classical
  simp only [positiveSampledPoints, Finset.mem_filter, Finset.mem_range]
  rw [Nat.lt_succ_iff, Nat.le_floor_iff hNd]
  tauto

theorem mem_sampledPoints {q : ℕ} {K : ZMod q → Set ℝ}
    {N d ρ : ℝ} {a : ℕ} (hNd : 0 ≤ N * d) :
    a ∈ sampledPoints K N d ρ ↔ a = 0 ∨
      (0 < a ∧ (a : ℝ) ≤ N * d ∧
        ∃ x ∈ K (a : ZMod q), |(a : ℝ) / N - x| < ρ) := by
  classical
  simp only [sampledPoints, Finset.mem_insert, mem_positiveSampledPoints hNd]

theorem zero_not_mem_positiveSampledPoints {q : ℕ}
    (K : ZMod q → Set ℝ) (N d ρ : ℝ) :
    0 ∉ positiveSampledPoints K N d ρ := by
  classical
  simp [positiveSampledPoints]

theorem card_sampledPoints {q : ℕ} (K : ZMod q → Set ℝ) (N d ρ : ℝ) :
    (sampledPoints K N d ρ).card = (positiveSampledPoints K N d ρ).card + 1 := by
  exact Finset.card_insert_of_notMem (zero_not_mem_positiveSampledPoints K N d ρ)

/-- Finite covers by grid cells give a measure bound, without any measurability
assumption on the covered set. -/
theorem grid_cover_volume_le {K : Set ℝ} {S : Finset ℕ} {N q : ℝ}
    (hN : 0 < N) (hq : 0 ≤ q)
    (hcover : ∀ x ∈ K, ∃ a ∈ S,
      (a : ℝ) / N ≤ x ∧ x < ((a : ℝ) + q) / N) :
    (volume K).toReal ≤ (S.card : ℝ) * q / N := by
  have hsub : K ⊆ ⋃ a ∈ S, Set.Ico ((a : ℝ) / N) (((a : ℝ) + q) / N) := by
    intro x hx
    obtain ⟨a, ha, hlo, hhi⟩ := hcover x hx
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hlo, hhi⟩⟩
  have hlen (a : ℕ) :
      volume (Set.Ico ((a : ℝ) / N) (((a : ℝ) + q) / N)) =
        ENNReal.ofReal (q / N) := by
    rw [Real.volume_Ico]
    congr 1
    ring
  have hvol : volume K ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal (q / N) := by
    calc
      volume K ≤ volume (⋃ a ∈ S,
        Set.Ico ((a : ℝ) / N) (((a : ℝ) + q) / N)) := measure_mono hsub
      _ ≤ ∑ a ∈ S, volume (Set.Ico ((a : ℝ) / N) (((a : ℝ) + q) / N)) :=
        measure_biUnion_finset_le _ _
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (q / N) := by
        simp_rw [hlen]
        simp
  have hfinite : (S.card : ℝ≥0∞) * ENNReal.ofReal (q / N) ≠ ⊤ := by finiteness
  have hr := ENNReal.toReal_mono hfinite hvol
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hq hN.le), mul_div_assoc]
    using hr

/-- Every fibre point is covered by the cell attached to a positive sample of
its own residue class. -/
theorem sampled_grid_cover {q : ℕ} [NeZero q]
    {K : ZMod q → Set ℝ} {N d ρ ε : ℝ}
    (hN : 0 < N) (hNd : 0 ≤ N * d) (hρ : 0 < ρ)
    (hK : ∀ j, K j ⊆ Set.Icc ε d)
    (hNε : (q : ℝ) < N * ε) (hNρ : (q : ℝ) < N * ρ)
    (j : ZMod q) :
    ∀ x ∈ K j, ∃ a ∈ positiveSampledPoints K N d ρ,
      (a : ZMod q) = j ∧ (a : ℝ) / N ≤ x ∧
        x < ((a : ℝ) + q) / N := by
  intro x hx
  have hxε := (hK j hx).1
  have hxd := (hK j hx).2
  have hNx : (q : ℝ) < N * x := by nlinarith
  obtain ⟨a, ha0, haj, hlo, hhi⟩ := exists_lower_grid_nat j hNx
  have hdivlo : (a : ℝ) / N ≤ x := (div_le_iff₀ hN).mpr (by nlinarith)
  have hdivhi : x < ((a : ℝ) + q) / N := (lt_div_iff₀ hN).mpr (by nlinarith)
  have hclose : |(a : ℝ) / N - x| < ρ := by
    rw [abs_lt]
    constructor
    · have hlower : x - ρ < (a : ℝ) / N :=
        (lt_div_iff₀ hN).mpr (by nlinarith)
      linarith
    · linarith
  refine ⟨a, ?_, haj, hdivlo, hdivhi⟩
  rw [mem_positiveSampledPoints hNd]
  refine ⟨ha0, by nlinarith, x, ?_, hclose⟩
  simpa only [haj] using hx

/-- Exact counting lower bound, summed over all residue classes. -/
theorem sampled_mass_le {q : ℕ} [NeZero q]
    {K : ZMod q → Set ℝ} {N d ρ ε : ℝ}
    (hN : 0 < N) (hNd : 0 ≤ N * d) (hρ : 0 < ρ)
    (hK : ∀ j, K j ⊆ Set.Icc ε d)
    (hNε : (q : ℝ) < N * ε) (hNρ : (q : ℝ) < N * ρ) :
    (∑ j : ZMod q, (volume (K j)).toReal) ≤
      ((positiveSampledPoints K N d ρ).card : ℝ) * q / N := by
  classical
  let S := positiveSampledPoints K N d ρ
  have hper (j : ZMod q) : (volume (K j)).toReal ≤
      ((S.filter (fun a : ℕ => (a : ZMod q) = j)).card : ℝ) * q / N := by
    apply grid_cover_volume_le hN (Nat.cast_nonneg q)
    intro x hx
    obtain ⟨a, ha, haj, hlo, hhi⟩ := sampled_grid_cover hN hNd hρ hK hNε hNρ j x hx
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, haj⟩, hlo, hhi⟩
  have hcard : (∑ j : ZMod q,
      ((S.filter (fun a : ℕ => (a : ZMod q) = j)).card : ℝ)) = (S.card : ℝ) := by
    have hc := Finset.card_eq_sum_card_fiberwise
      (f := fun a : ℕ => (a : ZMod q)) (s := S) (t := Finset.univ) (by simp)
    exact_mod_cast hc.symm
  calc
    (∑ j : ZMod q, (volume (K j)).toReal)
      ≤ ∑ j : ZMod q, ((S.filter (fun a : ℕ => (a : ZMod q) = j)).card : ℝ) * q / N :=
        Finset.sum_le_sum (fun j _ => hper j)
    _ = (∑ j : ZMod q, ((S.filter (fun a : ℕ => (a : ZMod q) = j)).card : ℝ)) * q / N := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    _ = ((positiveSampledPoints K N d ρ).card : ℝ) * q / N := by rw [hcard]

theorem normalized_sampled_mass_le {q : ℕ} [NeZero q]
    {K : ZMod q → Set ℝ} {N d ρ ε : ℝ}
    (hN : 0 < N) (hNd : 0 ≤ N * d) (hρ : 0 < ρ)
    (hK : ∀ j, K j ⊆ Set.Icc ε d)
    (hNε : (q : ℝ) < N * ε) (hNρ : (q : ℝ) < N * ρ) :
    (∑ j : ZMod q, (volume (K j)).toReal) / q ≤
      (((sampledPoints K N d ρ).card : ℝ) - 1) / N := by
  have hqN : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqN
  rw [card_sampledPoints, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  apply (div_le_iff₀ hqR).mpr
  have h := sampled_mass_le hN hNd hρ hK hNε hNρ
  calc
    (∑ j : ZMod q, (volume (K j)).toReal)
      ≤ ((positiveSampledPoints K N d ρ).card : ℝ) * q / N := h
    _ = ((positiveSampledPoints K N d ρ).card : ℝ) / N * q := by ring

/-- Convenient form for direct substitution into Lev's threshold. -/
theorem sampled_count_lower {q : ℕ} [NeZero q]
    {K : ZMod q → Set ℝ} {N d ρ ε : ℝ}
    (hN : 0 < N) (hNd : 0 ≤ N * d) (hρ : 0 < ρ)
    (hK : ∀ j, K j ⊆ Set.Icc ε d)
    (hNε : (q : ℝ) < N * ε) (hNρ : (q : ℝ) < N * ρ) :
    N * ((∑ j : ZMod q, (volume (K j)).toReal) / q) + 1 ≤
      ((sampledPoints K N d ρ).card : ℝ) := by
  have h := (le_div_iff₀ hN).mp
    (normalized_sampled_mass_le hN hNd hρ hK hNε hNρ)
  nlinarith

/-- The direct grid also provides two samples separated by exactly the modulus.
This proves that the gcd of the entire sample divides `q`. -/
theorem exists_two_sampled_points {q : ℕ} [NeZero q]
    {K : ZMod q → Set ℝ} {N d ρ ε : ℝ}
    (hN : 0 < N) (hNd : 0 ≤ N * d) (hρ : 0 < ρ)
    (hK : ∀ j, K j ⊆ Set.Icc ε d)
    (hNε : 2 * (q : ℝ) < N * ε) (hNρ : 2 * (q : ℝ) < N * ρ)
    {j : ZMod q} {x : ℝ} (hx : x ∈ K j) :
    ∃ b : ℕ, b ∈ positiveSampledPoints K N d ρ ∧
      b + q ∈ positiveSampledPoints K N d ρ := by
  have hqN : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqN
  have hxε := (hK j hx).1
  have hxd := (hK j hx).2
  have hNx : (q : ℝ) < N * x := by nlinarith
  obtain ⟨a, ha0, haj, hlo, hhi⟩ := exists_lower_grid_nat j hNx
  have hqaR : (q : ℝ) < a := by nlinarith
  have hqa : q < a := by exact_mod_cast hqaR
  let b : ℕ := a - q
  have hba : b + q = a := Nat.sub_add_cancel hqa.le
  have hbaR : (b : ℝ) + q = a := by exact_mod_cast hba
  have hb0 : 0 < b := Nat.sub_pos_iff_lt.mpr hqa
  have hbj : (b : ZMod q) = j := by
    have hb := congrArg (fun v : ℕ => (v : ZMod q)) hba
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero] at hb
    exact hb.trans haj
  have hclose (c : ℕ) (hc : (c : ℝ) ≤ N * x)
      (hc' : N * x < (c : ℝ) + 2 * q) :
      |(c : ℝ) / N - x| < ρ := by
    have hdiv : (c : ℝ) / N ≤ x := (div_le_iff₀ hN).mpr (by nlinarith)
    have hdiv' : x - ρ < (c : ℝ) / N := (lt_div_iff₀ hN).mpr (by nlinarith)
    rw [abs_lt]
    constructor <;> linarith
  have hamem : a ∈ positiveSampledPoints K N d ρ := by
    rw [mem_positiveSampledPoints hNd]
    refine ⟨ha0, by nlinarith, x, ?_, hclose a hlo (by nlinarith)⟩
    simpa only [haj] using hx
  have hbmem : b ∈ positiveSampledPoints K N d ρ := by
    rw [mem_positiveSampledPoints hNd]
    refine ⟨hb0, by nlinarith, x, ?_, hclose b (by nlinarith) (by nlinarith)⟩
    simpa only [hbj] using hx
  refine ⟨b, hbmem, ?_⟩
  simpa only [hba] using hamem

theorem sampled_gcd_dvd_modulus {q : ℕ} [NeZero q]
    {K : ZMod q → Set ℝ} {N d ρ ε : ℝ}
    (hN : 0 < N) (hNd : 0 ≤ N * d) (hρ : 0 < ρ)
    (hK : ∀ j, K j ⊆ Set.Icc ε d)
    (hNε : 2 * (q : ℝ) < N * ε) (hNρ : 2 * (q : ℝ) < N * ρ)
    {j : ZMod q} {x : ℝ} (hx : x ∈ K j) :
    (sampledPoints K N d ρ).gcd id ∣ q := by
  obtain ⟨b, hb, hbq⟩ := exists_two_sampled_points hN hNd hρ hK hNε hNρ hx
  have hb' : b ∈ sampledPoints K N d ρ := Finset.mem_insert_of_mem hb
  have hbq' : b + q ∈ sampledPoints K N d ρ := Finset.mem_insert_of_mem hbq
  have hgb : (sampledPoints K N d ρ).gcd id ∣ b := Finset.gcd_dvd hb'
  have hgbq : (sampledPoints K N d ρ).gcd id ∣ b + q := Finset.gcd_dvd hbq'
  exact (Nat.dvd_add_iff_right hgb).mpr hgbq

end Shortcut.W8LOW.Cyc
