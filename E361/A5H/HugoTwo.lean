module
public import A5H.GridMass

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Erdos361.A5H
open Erdos361.Final Erdos361.W0Contract

theorem grid_payment {q N : ℕ} [NeZero q] {ρ : ZMod q}
    {Ω : ZMod q → Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {ε d δ : ℝ} (hε : 0<ε) (hd : 0≤d) (hN : 0<N) (heven : 2∣N)
    (hlabel : (N : ZMod q)=ρ) (hmesh : (q : ℝ)/N≤δ)
    (hbudget : 2*(⌈d*(N : ℝ)⌉₊+q)≤N)
    (hsafe : ∀ w : List (ℝ×ZMod q),
      (∀ z∈w,thickLetter Ω ε d δ z) → ¬(timeSum w=1 ∧ labelSum w=ρ)) :
    prefixMass Ω d ≤ ε+d/3+((q : ℝ)+2)/(3*(N : ℝ)) := by
  let K := thickIntegerMonoid Ω ε d δ N
  let u := ⌈d*(N : ℝ)⌉₊+q
  have hmiss := thickIntegerMonoid_avoids hN hlabel hsafe
  have hU := integer_U_two K hmiss heven hbudget
  have hgrid := original_mass_grid (d := d) hΩ hε hN hmesh
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  have hUr : 3*((prefixPoints K u).card : ℝ)≤(u : ℝ)+1 := by exact_mod_cast hU
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hd hNr.le)
  have huR : (u : ℝ) < d*N+1+q := by dsimp [u];push_cast;linarith
  have hcount : ((prefixPoints K u).card : ℝ)/N≤d/3+((q : ℝ)+2)/(3*(N : ℝ)) := by
    apply (div_le_iff₀ hNr).mpr
    have he : (d/3+((q : ℝ)+2)/(3*(N : ℝ)))*N=d*N/3+((q : ℝ)+2)/3 := by
      field_simp
      <;> ring
    rw [he]
    linarith
  linarith

theorem eventual_grid_budget {q : ℕ} {d : ℝ} (hd : 0≤d) (hdhalf : d<1/2) :
    ∀ᶠ N : ℕ in atTop, 0<N ∧ 2*(⌈d*(N : ℝ)⌉₊+q)≤N := by
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (2*(q : ℝ)+2)
  have hsmall : ∀ᶠ N : ℕ in atTop,(2*(q : ℝ)+2)/(N : ℝ)<1-2*d :=
    hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ)<1-2*d))
  filter_upwards [eventually_ge_atTop 1,hsmall] with N hN hs
  refine ⟨by omega,?_⟩
  have hNr : (0 : ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh := (div_lt_iff₀ hNr).mp hs
  have hc := Nat.ceil_lt_add_one (mul_nonneg hd hNr.le)
  have hreal : 2*((⌈d*(N : ℝ)⌉₊ : ℝ)+q)≤(N : ℝ) := by nlinarith
  exact_mod_cast hreal

/-- The old H outlet required here, on every original odd cyclic object.
The proof uses exact U2 plus uniform labelled grid coverage, avoiding any
assumption that arbitrary original closed fibres are Riemann integrable. -/
theorem original_H_two {q : ℕ} [NeZero q] (hodd : ¬2∣q)
    {ρ : ZMod q} {Ω : ZMod q → Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {d : ℝ} (hd : 0≤d) (hdhalf : d<1/2) : prefixMass Ω d≤d/3 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,hδε,hsafe⟩ := safe_thickening hΩ hε d
  let seq := evenDiagonalSequence hodd ρ
  have hseq : Tendsto seq atTop atTop := evenDiagonalSequence_unbounded hodd ρ
  have hmesh : ∀ᶠ N : ℕ in atTop,(q : ℝ)/N≤δ :=
    (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)).eventually (ge_mem_nhds hδ)
  have hbudget := eventual_grid_budget (q := q) hd hdhalf
  have hbound : ∀ᶠ B : ℕ in atTop,
      prefixMass Ω d ≤ ε+d/3+((q : ℝ)+2)/(3*(seq B : ℝ)) := by
    filter_upwards [hseq.eventually hmesh,hseq.eventually hbudget] with B hm hb
    have hs := evenDiagonalSequence_spec hodd ρ B
    exact grid_payment hΩ hε hd hb.1 hs.2.1 hs.2.2 hm hb.2 hsafe
  have hlim : Tendsto (fun B : ℕ => ε+d/3+((q : ℝ)+2)/(3*(seq B : ℝ)))
      atTop (𝓝 (ε+d/3)) := by
    simpa only [div_mul_eq_div_div,add_zero,Function.comp_def] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ε+d/3) atTop (𝓝 (ε+d/3))).add
        ((tendsto_const_div_atTop_nhds_zero_nat (((q : ℝ)+2)/3)).comp hseq)
  have hh : prefixMass Ω d≤ε+d/3 := ge_of_tendsto hlim hbound
  linarith

#print axioms original_H_two
end Erdos361.A5H
