module
public import CRAssembly
public import Erdos361Final.BetaSupport
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import W0Lean.Propagation
public import W0Lean.Vendor.Kneser

@[expose] public section


set_option autoImplicit false

open Set MeasureTheory

namespace Erdos361.Final
open Erdos361.W0Contract






























































/-- In the absence of a positive gap, true finite multiples of arbitrarily
small clocks give the entire zero-label ray by closure. -/
theorem zeroRay_of_arbitrarily_small_clocks {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (htiny : ∀ ε : ℝ, 0 < ε → ∃ g t, t ∈ Ω g ∧ 0 < t ∧ t < ε) :
    Ici 0 ⊆ Ω 0 := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  rw [← (hΩ.closed 0).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let c : ℕ := Fintype.card Q
  have hc : 0 < (c : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Q)
  obtain ⟨g, s, hs, hspos, hsmall⟩ := htiny (ε / c) (div_pos hε hc)
  let r := (c : ℝ) * s
  have hr : r ∈ Ω 0 := by
    have h := hΩ.nsmul_mem hs c
    rwa [card_nsmul_eq_zero (x := g)] at h
  have hrpos : 0 < r := mul_pos hc hspos
  have hrε : r < ε := by
    dsimp [r]
    simpa [mul_comm] using (lt_div_iff₀ hc).mp hsmall
  let k := ⌊t / r⌋₊
  have h₁ : (k : ℝ) * r ≤ t :=
    (le_div_iff₀ hrpos).mp (Nat.floor_le (div_nonneg ht0 hrpos.le))
  have h₂ : t < ((k : ℝ) + 1) * r :=
    (div_lt_iff₀ hrpos).mp (Nat.lt_floor_add_one (t / r))
  refine ⟨(k : ℝ) * r, ?_, ?_⟩
  · simpa only [nsmul_zero] using hΩ.nsmul_mem hr k
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith [show ((k : ℝ) + 1) * r = (k : ℝ) * r + r by ring]

theorem fibre_missing_of_arbitrarily_small_clocks {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (htiny : ∀ ε : ℝ, 0 < ε → ∃ g t, t ∈ Ω g ∧ 0 < t ∧ t < ε) :
    Disjoint (Ω ν) (Icc 0 1) := by
  apply disjoint_left.mpr
  intro t ht hb
  have hr := zeroRay_of_arbitrarily_small_clocks hΩ htiny
    (show 1 - t ∈ Ici (0 : ℝ) from sub_nonneg.mpr hb.2)
  exact hΩ.avoids (by simpa using hΩ.additive ν 0 t (1 - t) ht hr)

/-- An actual early target excludes clocks accumulating at zero. -/
theorem positive_gap_of_early_target {Q : Type*} [Fintype Q] [AddCommGroup Q]
    {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    {t : ℝ} (ht : t ∈ Ω ν) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g s, s ∈ Ω g → 0 < s → ε ≤ s := by
  by_contra! hgap
  have hmiss := fibre_missing_of_arbitrarily_small_clocks hΩ (by
    intro ε hε
    obtain ⟨g, s, hs, hs0, hse⟩ := hgap ε hε
    exact ⟨g, s, hs, hs0, hse⟩)
  exact disjoint_left.mp hmiss ht ⟨ht0.le, ht1.le⟩


end Erdos361.Final

#print axioms Erdos361.Final.fibre_missing_of_arbitrarily_small_clocks
#print axioms Erdos361.Final.positive_gap_of_early_target
