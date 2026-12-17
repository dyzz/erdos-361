module
public import A5Low.ModelH

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Erdos361.A5Low
open Erdos361.Final Erdos361.W0Contract Erdos361.A5H

theorem grid_low {q N : ℕ} [NeZero q] {ρ : ZMod q}
    {Ω : ZMod q→Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {ε d δ : ℝ} (hε : 0<ε) (hd : 1/4≤d) (hN : 0<N) (hM : 12∣N)
    (hlab : (N:ZMod q)=ρ) (hmesh : (q:ℝ)/N≤δ)
    (hbudget : 3*(⌈d*(N:ℝ)⌉₊+q)≤N)
    (hsafe : ∀ w : List (ℝ×ZMod q), (∀z∈w,thickLetter Ω ε d δ z)→
      ¬(timeSum w=1 ∧ labelSum w=ρ)) :
    prefixMass Ω d≤ε+2*d/5-1/20+(2*(q:ℝ)+5)/(5*N) := by
  let K := thickIntegerMonoid Ω ε d δ N
  let u := ⌈d*(N:ℝ)⌉₊+q
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hceil := Nat.le_ceil (d*(N:ℝ))
  have hquarter : N≤4*u := by
    have hr : (N:ℝ)≤4*((⌈d*(N:ℝ)⌉₊:ℝ)+q) := by nlinarith
    exact_mod_cast hr
  have hu := integer_low_payment K (thickIntegerMonoid_avoids hN hlab hsafe) hM hquarter hbudget
  have huR : 20*((prefixPoints K u).card:ℝ)+(N:ℝ)≤8*(u:ℝ)+12 := by exact_mod_cast hu
  have hg := original_mass_grid (d:=d) hΩ hε hN hmesh
  have hc := Nat.ceil_lt_add_one (mul_nonneg (show 0≤d by linarith) hNr.le)
  have huR' : (u:ℝ)<d*N+1+q := by dsimp [u];push_cast;linarith
  have hcount : ((prefixPoints K u).card:ℝ)/N≤2*d/5-1/20+(2*(q:ℝ)+5)/(5*N) := by
    apply (div_le_iff₀ hNr).mpr
    have he : (2*d/5-1/20+(2*(q:ℝ)+5)/(5*N))*N=
        2*d*N/5-N/20+(2*q+5)/5 := by field_simp <;> ring
    rw [he]
    linarith
  linarith

theorem original_low_strict {q : ℕ} [NeZero q] {ρ : ZMod q}
    (hc : Nat.gcd q 12∣ρ.val) {Ω : ZMod q→Set ℝ}
    (hΩ : TargetAdmissible Ω ρ) {d : ℝ} (hd : 1/4≤d) (hlt : d<1/3) :
    prefixMass Ω d≤2*d/5-1/20 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,_,hsafe⟩ := safe_thickening hΩ hε d
  let seq := multipleSequence (by norm_num : 0<12) ρ hc
  have hseq := multipleSequence_unbounded (by norm_num : 0<12) ρ hc
  have hm : ∀ᶠ N : ℕ in atTop,(q:ℝ)/N≤δ :=
    (tendsto_const_div_atTop_nhds_zero_nat (q:ℝ)).eventually (ge_mem_nhds hδ)
  have hb := eventual_budget (q:=q) (by norm_num : 0<3) (by linarith : 0≤d) (by norm_num;linarith : (3:ℝ)*d<1)
  have hbound : ∀ᶠ B : ℕ in atTop,
      prefixMass Ω d≤ε+2*d/5-1/20+(2*(q:ℝ)+5)/(5*(seq B)) := by
    filter_upwards [hseq.eventually hm,hseq.eventually hb] with B hm hb
    have hs := multipleSequence_spec (by norm_num : 0<12) ρ hc B
    exact grid_low hΩ hε hd hb.1 hs.2.1 hs.2.2 hm hb.2 hsafe
  have hl : Tendsto (fun B : ℕ=>ε+2*d/5-1/20+(2*(q:ℝ)+5)/(5*(seq B)))
      atTop (𝓝 (ε+2*d/5-1/20)) := by
    simpa only [div_mul_eq_div_div,add_zero,Function.comp_def] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>ε+2*d/5-1/20) atTop (𝓝 (ε+2*d/5-1/20))).add
        ((tendsto_const_div_atTop_nhds_zero_nat ((2*(q:ℝ)+5)/5)).comp hseq)
  have ht := ge_of_tendsto hl hbound
  linarith

theorem original_low_closed {q : ℕ} [NeZero q] {ρ : ZMod q}
    (hc : Nat.gcd q 12∣ρ.val) {Ω : ZMod q→Set ℝ}
    (hΩ : TargetAdmissible Ω ρ) {d : ℝ} (hd : 1/4≤d) (hle : d≤1/3) :
    prefixMass Ω d≤2*d/5-1/20 := by
  rcases lt_or_eq_of_le hle with ht | rfl
  · exact original_low_strict hc hΩ hd ht
  · have he := prefix_closed_endpoint (fun g=>(hΩ.closed g).measurableSet)
      (a:=(1/4:ℝ)) (b:=(1/3:ℝ)) (s:=(2/5:ℝ)) (c:=(-1/20:ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (fun t ha hb=> by have ht:=original_low_strict hc hΩ ha hb;linarith)
    linarith

#print axioms original_low_closed
end Erdos361.A5Low
