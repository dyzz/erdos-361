module
public import Erdos361.Layered.Interface.MultiSourceGrowth
public import Erdos361.Layered.Interface.RealReflection
public import Erdos361.Layered.Interface.Mass
public import Erdos361.W0.Foundations
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section


/-!
# The deficit of a sumset

`deficit_le_sum`: the deficit `T - μ(B;T)` of an ideal `B` of an additive family `C`, estimated by
telescoping the growth inequality for a compact part `K` of `B[d]` and `E = C[d]`.  It is the common
source of the deficit bound `Erdos361.Paper.vacancy_phi` and of the half-density ray
`CoreJia.DenseConductor.ray_of_strict_half_density`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJia.MultiSourceAlgebra (sumFamilies)

namespace CoreJia.Deficit
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

omit [AddCommGroup Q] in
private theorem mass_le_prefix {K B : Q → Set ℝ} {t : ℝ} (h : ∀ q, K q ⊆ B q ∩ Icc 0 t) :
    mass K ≤ prefixMass B t := by
  unfold mass prefixMass intervalMass
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ =>
    ENNReal.toReal_mono (CoreJia.intervalMass_finite _ _) (measure_mono (h g))) (Nat.cast_nonneg _)

omit [Fintype Q] in
private theorem sums_absorb [DecidableEq Q] {B E K : Q → Set ℝ} {ρ : ℝ}
    (hadd : ∀ g h s t, s ∈ B g → t ∈ E h → s + t ∈ B (g + h))
    (hE : ∀ q, E q ⊆ Icc 0 ρ) (hK : ∀ q, K q ⊆ B q ∩ Icc 0 ρ) (k : ℕ) :
    ∀ q, sumFamilies (List.replicate k E ++ [K]) q ⊆ B q ∩ Icc 0 (((k + 1 : ℕ) : ℝ) * ρ) := by
  induction k with
  | zero =>
    intro q x hx
    obtain ⟨g, y, hy, z, hz, hyz⟩ := mem_iUnion.mp hx
    have hyz' : y + z = x := hyz
    subst hyz'
    simp only [sumFamilies] at hz
    split_ifs at hz with hq
    · rw [mem_singleton_iff] at hz
      obtain rfl : q = g := sub_eq_zero.mp hq
      subst hz
      simpa using hK _ hy
    · exact absurd hz (notMem_empty z)
  | succ k ih =>
    intro q x hx
    rw [List.replicate_succ, List.cons_append] at hx
    obtain ⟨g, y, hy, z, hz, hyz⟩ := mem_iUnion.mp hx
    have hyz' : y + z = x := hyz
    subst hyz'
    have hz' := ih _ hz
    have hy' := hE g hy
    refine ⟨?_, add_nonneg hy'.1 hz'.2.1, ?_⟩
    · have := hadd _ _ _ _ hz'.1 hy
      rwa [sub_add_cancel, add_comm] at this
    · have h1 := hy'.2
      have h2 := hz'.2.2
      push_cast at h2 ⊢
      linarith

/-- The growth estimate behind (1), with the true maximal time `ρ` of `C[d]` already relaxed to
`d`, for a compact part `K` of `B[d]`. -/
private theorem growth_sum [DecidableEq Q] {E K : Q → Set ℝ} {ρ d : ℝ} (hρ : 0 < ρ) (hρd : ρ ≤ d)
    (hEc : ∀ q, IsCompact (E q)) (hKc : ∀ q, IsCompact (K q)) (hE : ∀ q, E q ⊆ Icc 0 ρ)
    (hK : ∀ q, K q ⊆ Icc 0 ρ) (h0 : (0 : ℝ) ∈ E 0) {σ : Q} (hσ : ρ ∈ E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty} = ⊤) (hne : ∃ q, (K q).Nonempty) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ρ - mass (sumFamilies (List.replicate k E ++ [K])) ≤
      ∑ j ∈ Finset.range (k + 1), max 0 (d - mass K - j * mass E) := by
  induction k with
  | zero =>
    have h1 : mass (sumFamilies [K]) = mass K := by
      rw [CoreJia.MultiSourceAlgebra.sumFamilies_singleton]
    have h2 := le_max_right 0 (d - mass K)
    simp only [List.replicate_zero, List.nil_append, zero_add, Finset.sum_range_one,
      Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero]
    linarith
  | succ k ih =>
    have h := CoreJia.MultiSourceGrowth.mixed_repeated_increment hρ E K hEc hKc hE hK h0 hσ hgen
      hne k
    rw [Finset.sum_range_succ]
    have h3 : ρ - min ρ (mass K + ((k + 1 : ℕ) : ℝ) * mass E) ≤
        max 0 (d - mass K - ((k + 1 : ℕ) : ℝ) * mass E) := by
      rcases min_cases ρ (mass K + ((k + 1 : ℕ) : ℝ) * mass E) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · simp
      · exact le_max_of_le_right (by linarith)
    have e : ((k + 1 + 1 : ℕ) : ℝ) * ρ = ((k + 1 : ℕ) : ℝ) * ρ + ρ := by push_cast; ring
    rw [e]
    linarith

/-- The deficit of `B` up to `T`, for `B + C ⊆ B ⊆ C`.  The number of summands does not depend on
the compact set `K ⊆ B[d]`. -/
theorem deficit_le_sum {C B : Q → Set ℝ} (hzero : (0 : ℝ) ∈ C 0) (hclosed : ∀ q, IsClosed (C q))
    {d : ℝ} (hd : 0 < d) (hgen : AddSubgroup.closure {q | (C q ∩ Icc 0 d).Nonempty} = ⊤)
    (hx : 0 < prefixMass C d) (hBC : ∀ q, B q ⊆ C q)
    (hadd : ∀ g h s t, s ∈ B g → t ∈ C h → s + t ∈ B (g + h)) (T : ℝ) :
    ∃ n : ℕ, ∀ K : Q → Set ℝ, (∀ q, IsCompact (K q)) → (∀ q, K q ⊆ B q ∩ Icc 0 d) →
      (∃ q, (K q).Nonempty) →
      T - prefixMass B T ≤ ∑ j ∈ Finset.range n, max 0 (d - mass K - j * prefixMass C d) := by
  classical
  have _ : Nonempty Q := ⟨0⟩
  have hTc : IsCompact (⋃ q, C q ∩ Icc 0 d) :=
    isCompact_iUnion fun q => isCompact_Icc.inter_left (hclosed q)
  obtain ⟨ρ, hρm, hρ⟩ := hTc.exists_isGreatest
    ⟨0, mem_iUnion.mpr ⟨0, hzero, le_rfl, hd.le⟩⟩
  obtain ⟨σ, hσ, hρ0, hρd⟩ := mem_iUnion.mp hρm
  set E : Q → Set ℝ := fun q => C q ∩ Icc 0 d with hE
  have hEρ : ∀ q, E q ⊆ Icc 0 ρ := fun q x hx => ⟨hx.2.1, hρ (mem_iUnion.mpr ⟨q, hx⟩)⟩
  have hρpos : 0 < ρ := by
    have h1 : prefixMass C d ≤ prefixMass C ρ :=
      mass_le_prefix (K := E) fun q x hx => ⟨hx.1, hEρ q hx⟩
    linarith [Erdos361.W0Foundations.prefixMass_le C hρ0]
  obtain ⟨k, hk⟩ := exists_nat_ge (T / ρ)
  have hkT : T ≤ ((k + 1 : ℕ) : ℝ) * ρ := by
    rw [div_le_iff₀ hρpos] at hk
    push_cast
    linarith
  refine ⟨k + 1, fun K hKc hKB hne => ?_⟩
  have hKρ : ∀ q, K q ⊆ Icc 0 ρ := fun q t ht => hEρ q ⟨hBC q (hKB q ht).1, (hKB q ht).2⟩
  have h1 := growth_sum hρpos hρd (fun q => isCompact_Icc.inter_left (hclosed q)) hKc hEρ hKρ
    ⟨hzero, le_rfl, hd.le⟩ (σ := σ) ⟨hσ, hρ0, hρd⟩ hgen hne k
  have h2 := mass_le_prefix (sums_absorb (B := B) (E := E) (K := K)
    (fun g h s t hs ht => hadd g h s t hs ht.1) hEρ (fun q t ht => ⟨(hKB q ht).1, hKρ q ht⟩) k)
  have h3 := CoreJia.prefixMass_increment B hkT
  have hxE : mass E = prefixMass C d := rfl
  rw [hxE] at h1
  linarith

/-- If an additive family misses `(t, g)`, its deficit up to `t` is at least `t/2`. -/
theorem deficit_of_miss {C : Q → Set ℝ} (hclosed : ∀ q, IsClosed (C q))
    (hadd : ∀ g h s t, s ∈ C g → t ∈ C h → s + t ∈ C (g + h)) {t : ℝ} (ht : 0 ≤ t) {g : Q}
    (hmiss : t ∉ C g) : t / 2 ≤ t - prefixMass C t := by
  by_contra hlt
  push Not at hlt
  have hm : ∀ h, MeasurableSet (C h ∩ Icc 0 t) := fun h =>
    (hclosed h).measurableSet.inter measurableSet_Icc
  have e : mass (fun h => C h ∩ Icc 0 t) = prefixMass C t := rfl
  have hmem := CoreJia.RealReflection.reflection_of_mass_gt (fun h => C h ∩ Icc 0 t)
    (fun h => C h ∩ Icc 0 t) hm hm (L := 0) (R := t) (t := t) (η := g) ht
    (fun _ => inter_subset_right)
    (fun q x hx => by obtain ⟨h0, h1⟩ := hx.2; constructor <;> linarith) (by rw [e]; linarith)
  obtain ⟨h, a, ha, b, hb, hab⟩ := mem_iUnion.mp hmem
  have hab' : a + b = t := hab
  have := hadd _ _ _ _ ha.1 hb.1
  rw [add_sub_cancel, hab'] at this
  exact hmiss this

end CoreJia.Deficit
end
