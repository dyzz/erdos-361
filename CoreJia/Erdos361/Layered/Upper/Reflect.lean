module
public import Erdos361.Layered.Common.DenseConductor
public import Erdos361.Model.Final.Models
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Tactic
public import Erdos361.Layered.Common.CoreJiaR7Sparse
public import Erdos361.Layered.Interface.MultiSourceGrowth

@[expose] public section


/-! # Complementary layers and reflections (towards `lem:up-fullfibre`)

Raw two- and three-fold reflection bounds in `(1, α)`, and the vacancy bound
`1 - μ(C;1) ≤ (d-b) + (d-2b)⁺` for a relative source `C` whose labels on `[0,d]` generate, with
`b = μ(C;d)` and `3b > d`; then both combined, after restriction to the label subgroup. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Pointwise
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass sumset)
open CoreJiaR7 (RelSource)
open CoreJiaR7Counted (prefixMass_mono_set prefixMass_le_self exists_point_of_pos)

namespace Shortcut.W8UP

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The labels of `C` on `[0,d]`. -/
def labels (C : Q → Set ℝ) (d : ℝ) : AddSubgroup Q :=
  AddSubgroup.closure {q | (C q ∩ Icc 0 d).Nonempty}

theorem labels_mem {C : Q → Set ℝ} {d : ℝ} {g : Q} {t : ℝ} (h : t ∈ C g) (ht : t ∈ Icc 0 d) :
    g ∈ labels C d := AddSubgroup.subset_closure ⟨t, h, ht⟩

/-- The part of `[0,τ]` whose reflection in `(1,α)` avoids `C`. -/
def miss (C : Q → Set ℝ) (α : Q) (τ : ℝ) (q : Q) : Set ℝ :=
  Icc 0 τ ∩ {t | t ≤ 1 → 1 - t ∉ C (α - q)}

theorem miss_measurable {C : Q → Set ℝ} (hC : ∀ q, MeasurableSet (C q)) (α : Q) (τ : ℝ) (q : Q) :
    MeasurableSet (miss C α τ q) := by
  refine measurableSet_Icc.inter ?_
  have e : {t : ℝ | t ≤ 1 → 1 - t ∉ C (α - q)} =
      (Iic 1)ᶜ ∪ ((fun t : ℝ => 1 - t) ⁻¹' C (α - q))ᶜ := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_Iic, mem_preimage]
    tauto
  rw [e]
  exact measurableSet_Iic.compl.union
    (((measurable_const.sub measurable_id) (hC _)).compl)

theorem miss_le {C : Q → Set ℝ} (hC : ∀ q, MeasurableSet (C q)) (α : Q) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    mass (miss C α τ) ≤ τ - prefixMass C 1 + prefixMass C (1 - τ) := by
  have hs := CoreJiaR7Counted.prefixMass_split C (1 - τ) 1
  by_contra hlt
  push Not at hlt
  have hmem := CoreJia.RealReflection.reflection_of_mass_gt (miss C α τ)
    (fun h => C h ∩ Icc (1 - τ) 1) (miss_measurable hC α τ)
    (fun h => (hC h).inter measurableSet_Icc) (L := 0) (R := τ) (t := 1) (η := α) h0
    (fun _ => inter_subset_left)
    (fun q x hx => by obtain ⟨a, b⟩ := hx.2; constructor <;> linarith)
    (by linarith)
  obtain ⟨h, a, ha, b, hb, hab⟩ := mem_iUnion.mp hmem
  have hab' : a + b = 1 := hab
  have := ha.2 (by linarith [hb.2.1, ha.1.2])
  rw [show 1 - a = b by linarith] at this
  exact this hb.1

theorem miss_le_long {C : Q → Set ℝ} (hC : ∀ q, MeasurableSet (C q)) (α : Q) {τ : ℝ}
    (h1 : 1 ≤ τ) : mass (miss C α τ) ≤ τ - prefixMass C 1 := by
  by_contra hlt
  push Not at hlt
  have e : mass (fun h => C h ∩ Icc 0 1) = prefixMass C 1 := rfl
  have hmem := CoreJia.RealReflection.reflection_of_mass_gt (miss C α τ)
    (fun h => C h ∩ Icc 0 1) (miss_measurable hC α τ)
    (fun h => (hC h).inter measurableSet_Icc) (L := 0) (R := τ) (t := 1) (η := α) (by linarith)
    (fun _ => inter_subset_left)
    (fun q x hx => by obtain ⟨a, b⟩ := hx.2; constructor <;> linarith)
    (by rw [e]; linarith)
  obtain ⟨h, a, ha, b, hb, hab⟩ := mem_iUnion.mp hmem
  have hab' : a + b = 1 := hab
  have := ha.2 (by linarith [hb.2.1])
  rw [show 1 - a = b by linarith] at this
  exact this hb.1

/-- Two positive-mass families whose sums reflect into the complement of `C`. -/
theorem two_miss {C U W : Q → Set ℝ} (hC : ∀ q, MeasurableSet (C q))
    (hUm : ∀ q, MeasurableSet (U q)) (hWm : ∀ q, MeasurableSet (W q)) {α : Q} {a b : ℝ}
    (hU : 0 < prefixMass U a) (hW : 0 < prefixMass W b)
    (hav : ∀ g h s t, s ∈ U g → t ∈ W h → s ∈ Icc 0 a → t ∈ Icc 0 b → s + t ≤ 1 →
      1 - (s + t) ∉ C (α - (g + h))) :
    prefixMass U a + prefixMass W b ≤ mass (miss C α (a + b)) := by
  obtain ⟨g, s, hs, hsd⟩ := exists_point_of_pos hU
  obtain ⟨h, t, ht, htd⟩ := exists_point_of_pos hW
  exact CoreJia.RealFiniteGrowth.bounded_growth (fun q => U q ∩ Icc 0 a) (fun q => W q ∩ Icc 0 b)
    (miss C α (a + b)) (fun q => (hUm q).inter measurableSet_Icc)
    (fun q => (hWm q).inter measurableSet_Icc) (miss_measurable hC α _)
    (fun _ => inter_subset_right) (fun _ => inter_subset_right) (fun _ => inter_subset_left)
    (g := g) (h := h) ⟨hs, hsd⟩ ⟨ht, htd⟩
    (fun i j z w hz hw => ⟨⟨by linarith [hz.2.1, hw.2.1], by linarith [hz.2.2, hw.2.2]⟩,
      fun h1 => hav i j z w hz.1 hw.1 hz.2 hw.2 h1⟩)

/-- Three positive-mass families; two of them closed. -/
theorem three_miss {C U V W : Q → Set ℝ} (hC : ∀ q, MeasurableSet (C q))
    (hUm : ∀ q, MeasurableSet (U q)) (hVc : ∀ q, IsClosed (V q)) (hWc : ∀ q, IsClosed (W q))
    {α : Q} {a b c : ℝ}
    (hU : 0 < prefixMass U a) (hV : 0 < prefixMass V b) (hW : 0 < prefixMass W c)
    (hav : ∀ g h k s t r, s ∈ U g → t ∈ V h → r ∈ W k → s ∈ Icc 0 a → t ∈ Icc 0 b → r ∈ Icc 0 c →
      s + (t + r) ≤ 1 → 1 - (s + (t + r)) ∉ C (α - (g + (h + k)))) :
    prefixMass U a + (prefixMass V b + prefixMass W c) ≤ mass (miss C α (a + (b + c))) := by
  obtain ⟨g, s, hs, hsd⟩ := exists_point_of_pos hU
  obtain ⟨h, t, ht, htd⟩ := exists_point_of_pos hV
  obtain ⟨k, r, hr, hrd⟩ := exists_point_of_pos hW
  set V' : Q → Set ℝ := fun q => V q ∩ Icc 0 b
  set W' : Q → Set ℝ := fun q => W q ∩ Icc 0 c
  have hV'c : ∀ q, IsCompact (V' q) := fun q => isCompact_Icc.inter_left (hVc q)
  have hW'c : ∀ q, IsCompact (W' q) := fun q => isCompact_Icc.inter_left (hWc q)
  have h1 : prefixMass V b + prefixMass W c ≤ mass (sumset V' W') :=
    CoreJia.RealFiniteGrowth.compact_sumset_growth V' W' hV'c hW'c
      (fun _ => inter_subset_right) (fun _ => inter_subset_right) ⟨h, t, ht, htd⟩ ⟨k, r, hr, hrd⟩
  have hSm : ∀ q, MeasurableSet (sumset V' W' q) := fun q =>
    (isCompact_iUnion fun g => (hV'c g).add (hW'c (q - g))).isClosed.measurableSet
  have hSI : ∀ q, sumset V' W' q ⊆ Icc 0 (b + c) := by
    intro q x hx
    obtain ⟨g, y, hy, z, hz, rfl⟩ := mem_iUnion.mp hx
    exact ⟨add_nonneg hy.2.1 hz.2.1, add_le_add hy.2.2 hz.2.2⟩
  have h2 := CoreJia.RealFiniteGrowth.bounded_growth (fun q => U q ∩ Icc 0 a) (sumset V' W')
    (miss C α (a + (b + c))) (fun q => (hUm q).inter measurableSet_Icc) hSm
    (miss_measurable hC α _) (fun _ => inter_subset_right) hSI (fun _ => inter_subset_left)
    (g := g) (h := h + k) (s := s) (t := t + r) ⟨hs, hsd⟩
    (mem_iUnion.mpr ⟨h, t, ⟨ht, htd⟩, r, by
      rw [add_sub_cancel_left]; exact ⟨hr, hrd⟩, rfl⟩)
    (fun i j z w hz hw => by
      have hwI := hSI j hw
      obtain ⟨g', y, hy, x, hx, hyx⟩ := mem_iUnion.mp hw
      have hyx' : y + x = w := hyx
      subst hyx'
      refine ⟨⟨by linarith [hz.2.1, hwI.1], by linarith [hz.2.2, hwI.2]⟩, fun h1 => ?_⟩
      have := hav i g' (j - g') z y x hz.1 hy.1 hx.1 hz.2 hy.2 hx.2 h1
      rwa [add_sub_cancel] at this)
  have e : mass (fun q => U q ∩ Icc 0 a) = prefixMass U a := rfl
  rw [e] at h2
  linarith

/-! ## The vacancy bound -/

theorem vacancy {C : Q → Set ℝ} (hC : RelSource C) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (h3 : d < 3 * prefixMass C d) (hgen : labels C d = ⊤) :
    1 - prefixMass C 1 ≤ (d - prefixMass C d) + max 0 (d - 2 * prefixMass C d) := by
  classical
  haveI : Nonempty Q := ⟨0⟩
  set b := prefixMass C d with hb
  have hTc : IsCompact (⋃ q, C q ∩ Icc 0 d) :=
    isCompact_iUnion fun q => isCompact_Icc.inter_left (hC.closed q)
  obtain ⟨ρ, hρm, hρ⟩ := hTc.exists_isGreatest
    ⟨0, mem_iUnion.mpr ⟨0, hC.origin, le_rfl, hd.le⟩⟩
  obtain ⟨σ, hσ, hρ0, hρd⟩ := mem_iUnion.mp hρm
  set E : Q → Set ℝ := fun q => C q ∩ Icc 0 d with hE
  have hEρ : ∀ q, E q ⊆ Icc 0 ρ := fun q x hx => ⟨hx.2.1, hρ (mem_iUnion.mpr ⟨q, hx⟩)⟩
  have hbE : mass E = b := rfl
  have hbρ : b ≤ ρ := by
    have h1 : prefixMass C d ≤ prefixMass E ρ := by
      unfold prefixMass intervalMass
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) (Nat.cast_nonneg _)
      exact ENNReal.toReal_mono (CoreJia.intervalMass_finite _ _)
        (measure_mono fun x hx => ⟨hx, hEρ g hx⟩)
    exact h1.trans (prefixMass_le_self E hρ0)
  have hρpos : 0 < ρ := by linarith
  set D := (d - b) + max 0 (d - 2 * b) with hD
  have hgrow : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * ρ - D ≤
      mass (CoreJia.MultiSourceAlgebra.sumFamilies (List.replicate (k + 1) E)) := by
    have hinc := fun k => CoreJia.MultiSourceGrowth.repeated_increment hρpos E
      (fun q => isCompact_Icc.inter_left (hC.closed q)) hEρ ⟨hC.origin, le_rfl, hd.le⟩
      (σ := σ) ⟨hσ, hρ0, hρd⟩ hgen k
    have hm0 : ∀ A : Q → Set ℝ, 0 ≤ mass A := fun A =>
      div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Nat.cast_nonneg _)
    have hmax1 := le_max_left 0 (d - 2 * b)
    have hmax2 := le_max_right 0 (d - 2 * b)
    have base : ρ - D ≤ mass (CoreJia.MultiSourceAlgebra.sumFamilies (List.replicate 1 E)) ∧
        b ≤ mass (CoreJia.MultiSourceAlgebra.sumFamilies (List.replicate 1 E)) := by
      have h := hinc 0
      have h0 := hm0 (CoreJia.MultiSourceAlgebra.sumFamilies (List.replicate 0 E))
      rw [hbE, zero_add, Nat.cast_one, one_mul, min_eq_right hbρ] at h
      constructor <;> linarith
    intro k
    induction k with
    | zero => simpa using base.1
    | succ k ih =>
      have h := hinc (k + 1)
      rw [hbE] at h
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have e1 : ((0 + 1 + 1 : ℕ) : ℝ) = 2 := by norm_num
        rw [e1] at h ⊢
        have b1 := base.1
        have b2 := base.2
        rcases min_cases ρ (2 * b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;>
          simp only [zero_add] at h ⊢ <;> linarith
      · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hρ3 : ρ ≤ ((k + 1 + 1 : ℕ) : ℝ) * b := by push_cast; nlinarith
        rw [min_eq_left hρ3] at h
        push_cast at ih h ⊢
        linarith
  -- sums of points of `E` stay in `C`
  have hsub : ∀ k : ℕ, ∀ q, CoreJia.MultiSourceAlgebra.sumFamilies (List.replicate k E) q ⊆
      C q ∩ Icc 0 ((k : ℝ) * ρ) := by
    intro k
    induction k with
    | zero =>
      intro q x hx
      simp only [List.replicate_zero, CoreJia.MultiSourceAlgebra.sumFamilies] at hx
      split_ifs at hx with hq
      · subst hq
        rw [mem_singleton_iff] at hx
        subst hx
        exact ⟨hC.origin, by simp⟩
      · exact absurd hx (notMem_empty x)
    | succ k ih =>
      intro q x hx
      rw [List.replicate_succ] at hx
      obtain ⟨g, y, hy, z, hz, hyz⟩ := mem_iUnion.mp hx
      have hyz' : y + z = x := hyz
      subst hyz'
      have hz' := ih _ hz
      have hy' := hEρ g hy
      refine ⟨?_, add_nonneg hy'.1 hz'.2.1, ?_⟩
      · have := hC.additive _ _ _ _ hy.1 hz'.1
        rwa [add_sub_cancel] at this
      · push_cast
        have := hy'.2
        have := hz'.2.2
        linarith
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / ρ)
  have hk1 : 1 ≤ ((k + 1 : ℕ) : ℝ) * ρ := by
    rw [div_le_iff₀ hρpos] at hk
    push_cast
    nlinarith
  have h1 := hgrow k
  have h2 : mass (CoreJia.MultiSourceAlgebra.sumFamilies (List.replicate (k + 1) E)) ≤
      prefixMass C (((k + 1 : ℕ) : ℝ) * ρ) := by
    unfold mass prefixMass intervalMass
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) (Nat.cast_nonneg _)
    exact ENNReal.toReal_mono (CoreJia.intervalMass_finite _ _) (measure_mono (hsub (k + 1) g))
  have h4 := CoreJia.prefixMass_increment C hk1
  linarith

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.vacancy
#print axioms Shortcut.W8UP.three_miss
