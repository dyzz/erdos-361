module
public import A5H.GridRound
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Erdos361.A5H
open Erdos361.Final Erdos361.W0Contract

theorem truncated_fibre_grid {q N : ℕ} [NeZero q] {Ω : ZMod q → Set ℝ}
    {ε d δ : ℝ} (hε : 0<ε) (hN : 0<N) (hmesh : (q : ℝ)/N≤δ)
    (g : ZMod q) :
    volume.real (Ω g∩Icc ε d) ≤
      ((labelPoints (thickIntegerMonoid Ω ε d δ N) (⌈d*(N : ℝ)⌉₊+q) g).card : ℝ)*
        ((q : ℝ)/N) := by
  have hcover := rounded_source_cover (Ω := Ω) (d := d) hε hN hmesh g
  let F := labelPoints (thickIntegerMonoid Ω ε d δ N) (⌈d*(N : ℝ)⌉₊+q) g
  have hcompact : IsCompact (⋃ k∈F,gridCell q N k) :=
    F.isCompact_biUnion (fun k _ => isCompact_Icc)
  have hm := measureReal_mono (μ := volume) hcover hcompact.measure_lt_top.ne
  have hs := measureReal_biUnion_finset_le (μ := volume) F (gridCell q N)
  have hh := hm.trans hs
  simpa only [gridCell_mass,Finset.sum_const, nsmul_eq_mul] using hh

theorem truncate_fibre {q : ℕ} [NeZero q] {ρ : ZMod q}
    {Ω : ZMod q → Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {ε d : ℝ} (hε : 0≤ε) (g : ZMod q) :
    intervalMass (Ω g) d≤ε+volume.real (Ω g∩Icc ε d) := by
  have hsub : Ω g∩Icc 0 d⊆Icc 0 ε∪(Ω g∩Icc ε d) := by
    intro t ht
    by_cases hh : t≤ε
    · exact Or.inl ⟨ht.2.1,hh⟩
    · exact Or.inr ⟨ht.1,⟨by linarith,ht.2.2⟩⟩
  have hc : IsCompact (Icc 0 ε∪(Ω g∩Icc ε d)) :=
    isCompact_Icc.union (isCompact_Icc.inter_left (hΩ.closed g))
  have hh := (measureReal_mono (μ := volume) hsub hc.measure_lt_top.ne).trans
    (measureReal_union_le (μ := volume) _ _)
  have he : volume.real (Icc (0 : ℝ) ε)=ε := by
    rw [Real.volume_real_Icc,sub_zero,max_eq_left hε]
  rw [he] at hh
  exact hh

theorem labelPoints_card_sum {q : ℕ} [NeZero q] (K : AddSubmonoid ℕ) (u : ℕ) :
    ∑ g : ZMod q,(labelPoints K u g).card=(prefixPoints K u).card := by
  simpa [labelPoints] using Finset.sum_card_fiberwise_eq_card_filter
    (prefixPoints K u) (Finset.univ : Finset (ZMod q)) (fun k => (k : ZMod q))

/-- Original mass is covered by actual integer prefix points. The intervals
may overlap at endpoints; only subadditivity is used, so no mass is counted
as an extra source. -/
theorem original_mass_grid {q N : ℕ} [NeZero q] {ρ : ZMod q}
    {Ω : ZMod q → Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {ε d δ : ℝ} (hε : 0<ε) (hN : 0<N) (hmesh : (q : ℝ)/N≤δ) :
    prefixMass Ω d≤ε+
      ((prefixPoints (thickIntegerMonoid Ω ε d δ N) (⌈d*(N : ℝ)⌉₊+q)).card : ℝ)/N := by
  let K := thickIntegerMonoid Ω ε d δ N
  let u := ⌈d*(N : ℝ)⌉₊+q
  have hf (g : ZMod q) : intervalMass (Ω g) d≤
      ε+((labelPoints K u g).card : ℝ)*((q : ℝ)/N) :=
    (truncate_fibre hΩ hε.le g).trans
      (add_le_add (le_refl ε) (truncated_fibre_grid (Ω := Ω) (d := d) hε hN hmesh g))
  have hh := Finset.sum_le_sum (fun g (_ : g∈(Finset.univ : Finset (ZMod q))) => hf g)
  have hc : (∑ g : ZMod q,((labelPoints K u g).card : ℝ))=
      ((prefixPoints K u).card : ℝ) := by exact_mod_cast labelPoints_card_sum K u
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    ←Finset.sum_mul,hc] at hh
  have hqr : (0 : ℝ)<q := by exact_mod_cast NeZero.pos q
  unfold prefixMass
  simp only [ZMod.card]
  apply (div_le_iff₀ hqr).mpr
  have he : (ε+((prefixPoints K u).card : ℝ)/N)*q=
      (q : ℝ)*ε+((prefixPoints K u).card : ℝ)*((q : ℝ)/N) := by ring
  rw [he]
  exact hh

end Erdos361.A5H
