module
public import A5Low.CRT
public import A5Low.IntegerPayment
public import A5Low.EndpointTransfer
public import A5H.HugoTwo

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Erdos361.A5Low
open Erdos361.Final Erdos361.W0Contract Erdos361.A5H

theorem eventual_budget {q h : ℕ} (hh : 0<h) {d : ℝ}
    (hd : 0≤d) (hlt : (h:ℝ)*d<1) :
    ∀ᶠ N : ℕ in atTop,0<N ∧ h*(⌈d*(N:ℝ)⌉₊+q)≤N := by
  have hs : ∀ᶠ N : ℕ in atTop,((h:ℝ)*(q+1))/(N:ℝ)<1-h*d :=
    (tendsto_const_div_atTop_nhds_zero_nat ((h:ℝ)*(q+1))).eventually
      (gt_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop 1,hs] with N hN hs
  have hNr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have ht := (div_lt_iff₀ hNr).mp hs
  have hc := Nat.ceil_lt_add_one (mul_nonneg hd hNr.le)
  have hhr : (0:ℝ)<h := by exact_mod_cast hh
  refine ⟨by omega,?_⟩
  have hb : (h:ℝ)*((⌈d*(N:ℝ)⌉₊:ℝ)+q)≤N := by nlinarith
  exact_mod_cast hb

theorem grid_H {q N h M : ℕ} [NeZero q] {ρ : ZMod q}
    {Ω : ZMod q→Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    (hh : 0<h)
    (hU : ∀ (K : AddSubmonoid ℕ) {N u : ℕ}, N∉K→M∣N→h*u≤N→
      (h+1)*((Finset.Icc 1 u).filter (fun k=>k∈K)).card≤u+(h-1))
    {ε d δ : ℝ} (hε : 0<ε) (hd : 0≤d) (hN : 0<N) (hM : M∣N)
    (hlab : (N:ZMod q)=ρ) (hmesh : (q:ℝ)/N≤δ)
    (hbudget : h*(⌈d*(N:ℝ)⌉₊+q)≤N)
    (hsafe : ∀ w : List (ℝ×ZMod q), (∀z∈w,thickLetter Ω ε d δ z)→
      ¬(timeSum w=1 ∧ labelSum w=ρ)) :
    prefixMass Ω d≤ε+d/(h+1)+((q:ℝ)+h)/(((h:ℝ)+1)*N) := by
  let K := thickIntegerMonoid Ω ε d δ N
  let u := ⌈d*(N:ℝ)⌉₊+q
  have hu := hU K (thickIntegerMonoid_avoids hN hlab hsafe) hM hbudget
  have hg := original_mass_grid (d:=d) hΩ hε hN hmesh
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hhr : (0:ℝ)<h := by exact_mod_cast hh
  have hsub : ((h-1:ℕ):ℝ)=(h:ℝ)-1 := by rw [Nat.cast_sub (by omega)];norm_num
  have huR : ((h:ℝ)+1)*((prefixPoints K u).card:ℝ)≤(u:ℝ)+(h:ℝ)-1 := by
    have ht : ((h:ℝ)+1)*((prefixPoints K u).card:ℝ)≤(u:ℝ)+((h-1:ℕ):ℝ) := by
      exact_mod_cast hu
    rw [hsub] at ht
    linarith
  have hc := Nat.ceil_lt_add_one (mul_nonneg hd hNr.le)
  have huR' : (u:ℝ)<d*N+1+q := by dsimp [u];push_cast;linarith
  have hcount : ((prefixPoints K u).card:ℝ)/N≤d/(h+1)+((q:ℝ)+h)/(((h:ℝ)+1)*N) := by
    apply (div_le_iff₀ hNr).mpr
    have he : (d/(h+1)+((q:ℝ)+h)/(((h:ℝ)+1)*N))*N=
        (d*N+q+h)/((h:ℝ)+1) := by field_simp <;> ring
    rw [he]
    apply (le_div_iff₀ (by linarith : (0:ℝ)<h+1)).mpr
    nlinarith
  linarith

theorem original_H_strict {q M h : ℕ} [NeZero q] (hM : 0<M) (hh : 0<h)
    (hU : ∀ (K : AddSubmonoid ℕ) {N u : ℕ}, N∉K→M∣N→h*u≤N→
      (h+1)*((Finset.Icc 1 u).filter (fun k=>k∈K)).card≤u+(h-1))
    {ρ : ZMod q} (hc : Nat.gcd q M∣ρ.val)
    {Ω : ZMod q→Set ℝ} (hΩ : TargetAdmissible Ω ρ)
    {d : ℝ} (hd : 0≤d) (hlt : (h:ℝ)*d<1) :
    prefixMass Ω d≤d/(h+1) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ,hδ,_,hsafe⟩ := safe_thickening hΩ hε d
  let seq := multipleSequence hM ρ hc
  have hseq := multipleSequence_unbounded hM ρ hc
  have hm : ∀ᶠ N : ℕ in atTop,(q:ℝ)/N≤δ :=
    (tendsto_const_div_atTop_nhds_zero_nat (q:ℝ)).eventually (ge_mem_nhds hδ)
  have hb := eventual_budget (q:=q) hh hd hlt
  have hbound : ∀ᶠ B : ℕ in atTop,
      prefixMass Ω d≤ε+d/(h+1)+((q:ℝ)+h)/(((h:ℝ)+1)*(seq B)) := by
    filter_upwards [hseq.eventually hm,hseq.eventually hb] with B hm hb
    have hs := multipleSequence_spec hM ρ hc B
    exact grid_H hΩ hh hU hε hd hb.1 hs.2.1 hs.2.2 hm hb.2 hsafe
  have hl : Tendsto (fun B : ℕ=>ε+d/(h+1)+((q:ℝ)+h)/(((h:ℝ)+1)*(seq B)))
      atTop (𝓝 (ε+d/(h+1))) := by
    simpa only [div_mul_eq_div_div,add_zero,Function.comp_def] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>ε+d/(h+1)) atTop (𝓝 (ε+d/(h+1)))).add
        ((tendsto_const_div_atTop_nhds_zero_nat (((q:ℝ)+h)/((h:ℝ)+1))).comp hseq)
  have ht := ge_of_tendsto hl hbound
  linarith

#print axioms original_H_strict
end Erdos361.A5Low
