module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
public import Erdos361Final.Statement
public import Erdos361Final.Models
public import Erdos361Final.Assembly
public import Erdos361Final.FARProgress
public import Erdos361Final.BetaProgress
public import Erdos361Final.IntegratedAssembly
public import Erdos361Final.BetaReturnRealization
public import Erdos361Final.BetaFourResidual
public import Mathlib.Data.List.GetD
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
public import Erdos361Final.BetaScalarCandidate
public import Erdos361Final.BetaLocalizedCDF
public import Erdos361Final.BetaFourLong
public import Erdos361Final.BetaContinuousLongExit
public import Erdos361Final.BetaLeastRootShift
public import Erdos361Final.BetaClockLemma
public import Erdos361Entry.Lower
public import Erdos361Entry.Reflection
public import Erdos361Entry.Ring0

@[expose] public section


/-!
# Discharging three bridge contracts of the integrated assembly

`DistinctSumBridge`, `ReflectionBridge` and `LargeCutoffBridge` of `Erdos361.Final` are
proved here from the entry library (`ring0`, `G_reflect`).  The integrated end-to-end
theorem is restated with the remaining eight explicit premises.
-/
noncomputable section
open Filter Topology
namespace Erdos361.Unified
open Erdos361.Final Erdos361.Entry

theorem avoids_iff (n : ℕ) (A : Finset ℕ) : AvoidsSubsetSum n A ↔ ¬ IsSubsetSum A n := by
  unfold AvoidsSubsetSum IsSubsetSum
  constructor
  · rintro h ⟨B, hB, hs⟩
    exact h B (Finset.mem_powerset.mpr hB) hs.symm
  · intro h B hB hs
    exact h ⟨B, Finset.mem_powerset.mp hB, hs.symm⟩

/-- The two formalizations of the original extremal function agree. -/
theorem maxCard_eq_F (N n : ℕ) : maxSubsetSumAvoidingCard N n = F n N := by
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hA
    exact le_F ⟨Finset.mem_powerset.mp h1, (avoids_iff n A).mp h2⟩
  · exact F_le fun A hA => Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.1, (avoids_iff n A).mpr hA.2⟩)

/-- The two formalizations of the repeated-sum extremal function agree. -/
theorem repCard_eq_G (N n : ℕ) : repeatedAvoidanceCard N n = G n N := by
  classical
  unfold repeatedAvoidanceCard
  apply le_antisymm
  · apply Finset.sup_le
    intro A hA
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hA
    exact le_G ⟨Finset.mem_powerset.mp h1, h2⟩
  · exact G_le fun A hA => Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA.1, hA.2⟩)

theorem fNorm_eq (c : ℝ) (n : ℕ) : fNorm c n = (F n ⌊c * n⌋₊ : ℝ) / n := by
  simp only [fNorm, subsetSumAvoidanceNumber, maxCard_eq_F]

theorem gNorm_eq (d : ℝ) (n : ℕ) : gNorm d n = (G n ⌊d * n⌋₊ : ℝ) / n := by
  simp only [gNorm, repCard_eq_G]

/-- `DistinctSumBridge`, from Roth's theorem via `ring0`. -/
theorem distinctSumBridge : DistinctSumBridge := by
  intro c hc hc1
  rw [ErrorTendsToZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := ring0 (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm : ⌊c * n⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith)
  have h1 := hN n ((le_max_left _ _).trans hn) _ hm
  have h2 : (G n ⌊c * n⌋₊ : ℝ) ≤ F n ⌊c * n⌋₊ := by exact_mod_cast G_le_F n _
  rw [Real.dist_eq, sub_zero, fNorm_eq, gNorm_eq, ← sub_div, abs_lt]
  constructor
  · rw [lt_div_iff₀ hnR]; nlinarith
  · rw [div_lt_iff₀ hnR]; nlinarith

/-- Reflection with the floor and endpoint errors made explicit. -/
theorem reflect_error {c : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c < 1) {n : ℕ} (hnpos : 0 < n) :
    |(G n ⌊c * n⌋₊ : ℝ) - ((c - 1 / 2) * n + G n ⌊(1 - c) * n⌋₊)| ≤ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  set m := ⌊c * n⌋₊ with hm
  set k := ⌊(1 - c) * n⌋₊ with hk
  have hcn : (0 : ℝ) ≤ c * n := by nlinarith
  have hm_le : (m : ℝ) ≤ c * n := Nat.floor_le hcn
  have hm_gt : c * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmn : m < n := by
    have : (m : ℝ) < n := lt_of_le_of_lt hm_le (by nlinarith)
    exact_mod_cast this
  have hnm : n ≤ 2 * m + 1 := by
    have : (n : ℝ) < 2 * (m : ℝ) + 2 := by nlinarith
    have : n < 2 * m + 2 := by exact_mod_cast this
    omega
  have hk_le : (k : ℝ) ≤ (1 - c) * n := Nat.floor_le (by nlinarith)
  have hk_gt : (1 - c) * n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk1 : n - m - 1 ≤ k := by
    have : ((n - m - 1 : ℕ) : ℝ) < (k : ℝ) + 1 := by
      have e : ((n - m - 1 : ℕ) : ℝ) = (n : ℝ) - m - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [e]; nlinarith
    have : n - m - 1 < k + 1 := by exact_mod_cast this
    omega
  have hk2 : k ≤ n - m - 1 + 1 := by
    have : (k : ℝ) ≤ (n : ℝ) - m := by nlinarith
    have : (k : ℝ) ≤ ((n - m : ℕ) : ℝ) := by rw [Nat.cast_sub hmn.le]; exact this
    have : k ≤ n - m := by exact_mod_cast this
    omega
  have hGk_le : G n k ≤ G n (n - m - 1) + 1 := (G_mono n hk2).trans (G_succ_le n _)
  have hGk_ge : G n (n - m - 1) ≤ G n k := G_mono n hk1
  have hrefl := G_reflect hnm hmn
  have hhalf1 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have hhalf2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    exact_mod_cast this
  have hreflR : (G n m : ℝ) = (m : ℝ) - ((n / 2 : ℕ) : ℝ) + G n (n - m - 1) := by
    have h : n / 2 ≤ m := by omega
    rw [hrefl]; push_cast [Nat.cast_sub h]; ring
  have hGkR1 : (G n k : ℝ) ≤ (G n (n - m - 1) : ℝ) + 1 := by exact_mod_cast hGk_le
  have hGkR2 : (G n (n - m - 1) : ℝ) ≤ G n k := by exact_mod_cast hGk_ge
  rw [abs_le]
  constructor <;> nlinarith

/-- `ReflectionBridge`, from the exact reflection identity. -/
theorem reflectionBridge : ReflectionBridge := by
  intro c hc hc1
  rw [ErrorTendsToZero, Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (⌈2 / ε⌉₊ + 1), fun n hn => ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hbig : 2 / ε < n := by
    have h1 : 2 / ε ≤ ⌈2 / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    push_cast at h2; linarith
  rw [div_lt_iff₀ hε] at hbig
  have h := reflect_error hc.le hc1 hn1
  rw [abs_le] at h
  rw [Real.dist_eq, sub_zero, gNorm_eq, gNorm_eq]
  have e : (G n ⌊c * n⌋₊ : ℝ) / n - (c - 1 / 2 + (G n ⌊(1 - c) * n⌋₊ : ℝ) / n)
      = ((G n ⌊c * n⌋₊ : ℝ) - ((c - 1 / 2) * n + G n ⌊(1 - c) * n⌋₊)) / n := by
    field_simp
  rw [e, abs_lt]
  constructor
  · rw [lt_div_iff₀ hnR]; nlinarith
  · rw [div_lt_iff₀ hnR]; nlinarith

/-- Elements above `n` are free: `F(n,m) = F(n,n-1) + (m-n)` for `1 ≤ n ≤ m`. -/
theorem F_large {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) : F n m = F n (n - 1) + (m - n) := by
  classical
  apply le_antisymm
  · refine F_le fun A hA => ?_
    have hnA : n ∉ A := fun h => hA.2 ⟨{n}, by simpa using h, by simp⟩
    set A0 := A.filter (fun x => x < n) with hA0
    set A1 := A.filter (fun x => ¬ x < n) with hA1
    have hsplit : A0.card + A1.card = A.card := Finset.card_filter_add_card_filter_not _
    have h0 : FAdm n (n - 1) A0 := by
      refine ⟨fun x hx => ?_, ?_⟩
      · have h := Finset.mem_filter.mp hx
        have := Finset.mem_Icc.mp (hA.1 h.1)
        exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
      · rintro ⟨B, hB, hs⟩
        exact hA.2 ⟨B, hB.trans (Finset.filter_subset _ _), hs⟩
    have h1 : A1.card ≤ m - n := by
      have : A1 ⊆ Finset.Icc (n + 1) m := by
        intro x hx
        have h := Finset.mem_filter.mp hx
        have h2 := Finset.mem_Icc.mp (hA.1 h.1)
        have h3 : x ≠ n := fun e => hnA (e ▸ h.1)
        exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
      have := Finset.card_le_card this
      rw [Nat.card_Icc] at this
      omega
    have := le_F h0
    omega
  · obtain ⟨A0, hA0, hc0⟩ : ∃ A0, FAdm n (n - 1) A0 ∧ A0.card = F n (n - 1) := by
      have hne : {k | ∃ A, FAdm n (n - 1) A ∧ A.card = k}.Nonempty := by
        refine ⟨0, ∅, ⟨by simp, ?_⟩, rfl⟩
        rintro ⟨B, hB, hs⟩
        have : B = ∅ := Finset.subset_empty.mp hB
        subst this
        simp at hs
        omega
      exact Nat.sSup_mem hne (F_bdd _ _)
    have hdisj : Disjoint A0 (Finset.Icc (n + 1) m) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      have := Finset.mem_Icc.mp (hA0.1 hx)
      have := Finset.mem_Icc.mp hx2
      omega
    have hadm : FAdm n m (A0 ∪ Finset.Icc (n + 1) m) := by
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_union.mp hx with h | h
        · have := Finset.mem_Icc.mp (hA0.1 h)
          exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
        · have := Finset.mem_Icc.mp h
          exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      · rintro ⟨B, hB, hs⟩
        apply hA0.2
        refine ⟨B, fun x hx => ?_, hs⟩
        rcases Finset.mem_union.mp (hB hx) with h | h
        · exact h
        · exfalso
          have h1 := Finset.mem_Icc.mp h
          have h2 : x ≤ ∑ y ∈ B, y := Finset.single_le_sum (f := fun y => y)
            (fun _ _ => Nat.zero_le _) hx
          omega
    have := le_F hadm
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at this
    omega

/-- `LargeCutoffBridge`: for `c ≥ 1` the main term is `c - 1/2`. -/
theorem largeCutoffBridge : LargeCutoffBridge := by
  intro c hc
  rw [ErrorTendsToZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := ring0 (ε / 2) (half_pos hε)
  refine ⟨max N (max 1 (⌈4 / ε⌉₊ + 1)), fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hbig : 4 / ε < n := by
    have h1 : 4 / ε ≤ ⌈4 / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈4 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    push_cast at h2; linarith
  rw [div_lt_iff₀ hε] at hbig
  set m := ⌊c * n⌋₊ with hm
  have hcn : (0 : ℝ) ≤ c * n := by nlinarith
  have hm_le : (m : ℝ) ≤ c * n := Nat.floor_le hcn
  have hm_gt : c * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnm : n ≤ m := Nat.le_floor (by nlinarith)
  have hFl := F_large hn1 hnm
  have hGr : G n (n - 1) = (n - 1 - n / 2) + G n (n - (n - 1) - 1) :=
    G_reflect (by omega) (by omega)
  have hG0 : G n (n - (n - 1) - 1) = 0 := by
    have : n - (n - 1) - 1 = 0 := by omega
    rw [this]; exact Nat.le_zero.mp (G_le_self n 0)
  have hGF : G n (n - 1) ≤ F n (n - 1) := G_le_F n _
  have hFG := hN n hnN (n - 1) (Nat.sub_le n 1)
  have hGval : G n (n - 1) = n - 1 - n / 2 := by omega
  have hhalf1 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have hhalf2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    exact_mod_cast this
  have hGR : (G n (n - 1) : ℝ) = (n : ℝ) - 1 - ((n / 2 : ℕ) : ℝ) := by
    rw [hGval, Nat.cast_sub (by omega), Nat.cast_sub hn1]; simp
  have hGFR : (G n (n - 1) : ℝ) ≤ F n (n - 1) := by exact_mod_cast hGF
  have hFR : (F n m : ℝ) = F n (n - 1) + ((m : ℝ) - n) := by
    rw [hFl]; push_cast [Nat.cast_sub hnm]; ring
  rw [Real.dist_eq, sub_zero, fNorm_eq, ← hm]
  have e : (F n m : ℝ) / n - (c - 1 / 2) = ((F n m : ℝ) - (c - 1 / 2) * n) / n := by
    field_simp
  rw [e, abs_lt]
  constructor
  · rw [lt_div_iff₀ hnR]; nlinarith
  · rw [div_lt_iff₀ hnR]; nlinarith


end Erdos361.Unified
