module
-- W8EX port: verbatim copy of `CoreJia.PhaseAveragedMass` (port436), module/namespace renamed (tools/port.py).
public import W0Lean.Foundations
public import Shortcut.W8EX.Port.PhaseMeasure

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Normalized finite-fibre mass and averaging for disjoint common phase strips.
The all-frequency upper bound is only an analytic bounding lemma; the original
Model wrapper separately supplies each bound by an actual ordinary completion.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace Shortcut.W8EX.CoreJia.PhaseAveragedMass
open _root_.CoreJia
open Erdos361.W0Contract Erdos361.W0Foundations

variable {Q : Type*}

def strip {r : ℕ} (c : ℝ) (B : Fin r → Q → Set ℝ) (α : ℝ) (N : ℕ)
    (i : Fin r) (g : Q) : Set ℝ :=
  B i g ∩ PhaseMeasure.scaledWindow ((N : ℝ)+α)
    (α*c*(i.val : ℝ)/r) (α*c*((i.val : ℝ)+1)/r)

def source {r : ℕ} (J : Q → Set ℝ) (c : ℝ) (B : Fin r → Q → Set ℝ)
    (α : ℝ) (N : ℕ) (g : Q) : Set ℝ :=
  J g ∪ ⋃ i : Fin r, strip c B α N i g

theorem strip_measurable {r : ℕ} (c : ℝ) (B : Fin r → Q → Set ℝ)
    (hB : ∀ i g, MeasurableSet (B i g)) (α : ℝ) (N : ℕ) (i : Fin r) (g : Q) :
    MeasurableSet (strip c B α N i g) :=
  (hB i g).inter (PhaseMeasure.scaledWindow_measurable _ _ _)

theorem source_measurable {r : ℕ} (J : Q → Set ℝ)
    (hJ : ∀ g, MeasurableSet (J g)) (c : ℝ) (B : Fin r → Q → Set ℝ)
    (hB : ∀ i g, MeasurableSet (B i g)) (α : ℝ) (N : ℕ) (g : Q) :
    MeasurableSet (source J c B α N g) :=
  (hJ g).union (MeasurableSet.iUnion (fun i => strip_measurable c B hB α N i g))

theorem strips_disjoint {r : ℕ} (c : ℝ) (B : Fin r → Q → Set ℝ) {α : ℝ}
    (hα : 0 < α) (hc : 0 < c) (N : ℕ) (g : Q) : Pairwise (fun i j =>
      Disjoint (strip c B α N i g) (strip c B α N j g)) := by
  exact by intro i j hij
           apply Set.disjoint_left.mpr
           intro t hi hj
           have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from Nat.zero_lt_of_lt i.isLt)
           have hi' := hi.2
           have hj' := hj.2
           change α*c*(i.val : ℝ)/r < _ ∧ _ < α*c*((i.val : ℝ)+1)/r at hi'
           change α*c*(j.val : ℝ)/r < _ ∧ _ < α*c*((j.val : ℝ)+1)/r at hj'
           have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
           rcases lt_or_gt_of_ne hne with h | h
           · have hn : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_iff.mpr h)
             have hc : α*c*((i.val : ℝ)+1)/r ≤ α*c*(j.val : ℝ)/r :=
               div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (mul_pos hα hc).le) hr.le
             linarith
           · have hn : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_iff.mpr h)
             have hc : α*c*((j.val : ℝ)+1)/r ≤ α*c*(i.val : ℝ)/r :=
               div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (mul_pos hα hc).le) hr.le
             linarith

private theorem intervalMass_union {A B : Set ℝ} (hB : MeasurableSet B)
    (hd : Disjoint A B) (d : ℝ) :
    intervalMass (A ∪ B) d = intervalMass A d + intervalMass B d := by
  unfold intervalMass
  rw [union_inter_distrib_right,
    measure_union (hd.mono Set.inter_subset_left Set.inter_subset_left) (hB.inter measurableSet_Icc),
    ENNReal.toReal_add (intervalMass_lt_top A d).ne (intervalMass_lt_top B d).ne]

private theorem intervalMass_iUnion {r : ℕ} (B : Fin r → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i)) (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (d : ℝ) : intervalMass (⋃ i, B i) d = ∑ i, intervalMass (B i) d := by
  unfold intervalMass
  rw [iUnion_inter]
  exact measureReal_iUnion_fintype
    (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun i => (hB i).inter measurableSet_Icc)
    (fun i => (intervalMass_lt_top (B i) d).ne)

variable [Fintype Q]

/-- Exact disjoint mass accounting for one common output; J is charged once. -/
theorem source_mass {r : ℕ} (J : Q → Set ℝ) (d c : ℝ) (B : Fin r → Q → Set ℝ)
    (hB : ∀ i g, MeasurableSet (B i g))
    (hBJ : ∀ i g, Disjoint (B i g) (J g))
    {α : ℝ} (hα : 0 < α) (hc : 0 < c) (N : ℕ) :
    prefixMass (source J c B α N) d =
      prefixMass J d + ∑ i, prefixMass (strip c B α N i) d := by
  have hdis (g : Q) : Disjoint (J g) (⋃ i, strip c B α N i g) := by
    apply Set.disjoint_left.mpr
    intro t ht hs
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
    exact Set.disjoint_left.mp (hBJ i g) hi.1 ht
  have hm (g : Q) : intervalMass (source J c B α N g) d =
      intervalMass (J g) d + ∑ i, intervalMass (strip c B α N i g) d := by
    rw [source, intervalMass_union (MeasurableSet.iUnion (fun i => strip_measurable c B hB α N i g))
      (hdis g), intervalMass_iUnion _ (fun i => strip_measurable c B hB α N i g)
        (strips_disjoint c B hα hc N g)]
  unfold prefixMass
  simp_rw [hm]
  rw [Finset.sum_add_distrib, add_div, Finset.sum_comm]
  simp only [Finset.sum_div]

theorem strip_mass_limit {r : ℕ} (hr : 0 < r) (d c : ℝ) (B : Fin r → Q → Set ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hB : ∀ i g, MeasurableSet (B i g))
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (i : Fin r) :
    Tendsto (fun N : ℕ => prefixMass (strip c B α N i) d) atTop
      (𝓝 (α*c / r * prefixMass (B i) d)) := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hi : (i.val : ℝ)+1 ≤ r := by exact_mod_cast (Nat.succ_le_iff.mpr i.isLt)
  have ha : 0 ≤ α*c*(i.val : ℝ)/r := by positivity
  have hab : α*c*(i.val : ℝ)/r ≤ α*c*((i.val : ℝ)+1)/r := by
    gcongr
    linarith
  have hac : α*c ≤ 1 := by nlinarith
  have hb : α*c*((i.val : ℝ)+1)/r ≤ 1 := by
    apply (div_le_iff₀ hrr).mpr
    nlinarith
  have hfreq : Tendsto (fun N : ℕ => (N : ℝ)+α) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht (g : Q) := PhaseMeasure.tendsto_borel_closed_prefix ha hab hb
    (fun N : ℕ => (N : ℝ)+α) hfreq (B i g) (hB i g) d
  have he (N : ℕ) (g : Q) : intervalMass (strip c B α N i g) d =
      volume.real ((B i g ∩ Icc 0 d) ∩ PhaseMeasure.scaledWindow ((N : ℝ)+α)
        (α*c*(i.val : ℝ)/r) (α*c*((i.val : ℝ)+1)/r)) := by
    unfold intervalMass strip Measure.real
    congr 2
    ext t
    simp only [mem_inter_iff]
    tauto
  have hwidth : α*c*((i.val : ℝ)+1)/r - α*c*(i.val : ℝ)/r = α*c/r := by ring
  have hsum := (tendsto_finsetSum Finset.univ (fun g _ => ht g)).div_const
    (Fintype.card (Q) : ℝ)
  simp only [prefixMass]
  simp_rw [he]
  simpa only [hwidth, ← Finset.mul_sum, ← mul_div_assoc,
    intervalMass, measureReal_def] using hsum

/-- An analytic bound for finite common-phase sources. The original Model
wrapper constructs each all-frequency bound from pointwise word safety. -/
theorem finite_phase_price {r : ℕ} (hr : 0 < r) (J : Q → Set ℝ)
    (d U c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (B : Fin r → Q → Set ℝ) (hB : ∀ i g, MeasurableSet (B i g))
    (hBJ : ∀ i g, Disjoint (B i g) (J g))
    (hpay : ∀ (α : ℝ), 0 < α → α < 1 → ∀ (N : ℕ),
      prefixMass (source J c B α N) d ≤ U) :
    prefixMass J d + c/r * (∑ i, prefixMass (B i) d) ≤ U := by
  have hfixed (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
      prefixMass J d + α*c/r * (∑ i, prefixMass (B i) d) ≤ U := by
    have ht := (tendsto_finsetSum Finset.univ
      (fun i _ => strip_mass_limit hr d c B hc hc1 hB hα hα1 i)).const_add (prefixMass J d)
    have hineq : ∀ᶠ N in atTop,
        prefixMass J d + ∑ i, prefixMass (strip c B α N i) d ≤ U :=
      Eventually.of_forall fun N => by
        simpa only [source_mass J d c B hB hBJ hα hc N] using hpay α hα hα1 N
    have h := le_of_tendsto ht hineq
    simpa only [← Finset.mul_sum] using h
  have hpos : ∀ᶠ α : ℝ in 𝓝[<] 1, 0 < α :=
    nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Ioi 0))
  have hineq : ∀ᶠ α : ℝ in 𝓝[<] 1,
      prefixMass J d + α*c/r * (∑ i, prefixMass (B i) d) ≤ U := by
    filter_upwards [hpos, self_mem_nhdsWithin] with α hα hα1
    exact hfixed α hα hα1
  have hcont : Continuous (fun α : ℝ =>
      prefixMass J d + α*c/r * (∑ i, prefixMass (B i) d)) := by fun_prop
  have ht := hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have h := le_of_tendsto ht hineq
  simpa only [one_mul] using h

end Shortcut.W8EX.CoreJia.PhaseAveragedMass

