module
public import CoreJia.MixedGrowth
public import CoreJia.DenseConductor
public import CoreJia.HalfSupport
public import RootTargetClosed

@[expose] public section

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace CoreJiaOrdinaryThird
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations CoreJia.RealFiniteGrowth
variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- The strict half-density conductor already gives the universal half bound. -/
theorem half_bound {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0<d) (hd2 : d ≤ 1/2) : prefixMass Ω d ≤ d/2 := by
  by_contra hn
  have h := CoreJia.DenseConductor.ray_of_strict_half_density Ω hΩ.origin hΩ.closed hΩ.additive hd
    (lt_of_not_ge hn) ν
  exact hΩ.avoids (h (by change 2*(d-prefixMass Ω d) ≤ 1; linarith))

/-- Compact actual generating sources have the sharp one-third upper bound. -/
theorem generating_source_bound {Ω E : G → Set ℝ} {ν : G}
    (hΩ : TargetAdmissible Ω ν) {L : ℝ} (hL : 0<L) (hL2 : L ≤ 1/2)
    (hEc : ∀ g, IsCompact (E g)) (hE : ∀ g, E g ⊆ Icc 0 L)
    (hsub : ∀ g, E g ⊆ Ω g) (hzero : (0:ℝ)∈E 0)
    {σ : G} (hend : L∈E σ)
    (hgen : AddSubgroup.closure {g | (E g).Nonempty}=⊤) : mass E ≤ L/3 := by
  classical
  by_contra hn
  have hm : L/3 < mass E := lt_of_not_ge hn
  have hg := CoreJia.MixedGrowth.mixed_growth_aligned hL E E hEc hEc hE hE hzero hend hgen ⟨0,0,hzero⟩
  have hmono : mass (sumset E E) ≤ prefixMass Ω (2*L) := by
    unfold mass prefixMass intervalMass
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro q _
    apply ENNReal.toReal_mono (intervalMass_lt_top (Ω q) (2*L)).ne
    apply measure_mono
    rintro t ht
    obtain ⟨g,u,hu,v,hv,rfl⟩ := mem_iUnion.mp ht
    have hu' := hE g hu
    have hv' := hE (q-g) hv
    refine ⟨?_,by dsimp; linarith [hu'.1,hv'.1],by dsimp; linarith [hu'.2,hv'.2]⟩
    simpa using hΩ.additive g (q-g) u v (hsub g hu) (hsub (q-g) hv)
  have hlarge : L < prefixMass Ω (2*L) :=
    (lt_min (by linarith) (by linarith)).trans_le (hg.trans hmono)
  have hr := CoreJia.DenseConductor.ray_of_strict_half_density Ω hΩ.origin hΩ.closed hΩ.additive
    (by linarith : 0<2*L) (by linarith : (2*L)/2 < prefixMass Ω (2*L)) ν
  exact hΩ.avoids (hr (by change 2*(2*L-prefixMass Ω (2*L)) ≤ 1; linarith))

/-- The actual last time of a compact nonzero prefix, without replacing atoms by essential support. -/
theorem generating_prefix_bound {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0<d) (hd2 : d ≤ 1/2)
    (hgen : AddSubgroup.closure {g | (Ω g ∩ Icc 0 d).Nonempty}=⊤) :
    prefixMass Ω d ≤ d/3 := by
  classical
  by_cases hp : 0<prefixMass Ω d
  swap
  · linarith
  let E := fun g => Ω g ∩ Icc 0 d
  let T : Set ℝ := ⋃ g, E g
  have hc : IsCompact T := isCompact_iUnion (fun g => isCompact_Icc.inter_left (hΩ.closed g))
  have hne : T.Nonempty := ⟨0,mem_iUnion.mpr ⟨0,hΩ.origin,by constructor <;> linarith⟩⟩
  have hmax : sSup T ∈ T := hc.sSup_mem hne
  obtain ⟨σ,hσ⟩ := mem_iUnion.mp hmax
  have hle : sSup T ≤ d := hσ.2.2
  have hpos : 0<sSup T := by
    obtain ⟨g,t,ht,ht0,htd⟩ := CoreJia.DenseConductor.prefix_positive_point Ω hp
    have hi : t∈T := mem_iUnion.mpr ⟨g,ht,ht0.le,htd⟩
    exact ht0.trans_le (le_csSup hc.bddAbove hi)
  have hEb : ∀ g, E g ⊆ Icc 0 (sSup T) := by
    intro g t ht
    exact ⟨ht.2.1,le_csSup hc.bddAbove (mem_iUnion.mpr ⟨g,ht⟩)⟩
  have hb := generating_source_bound hΩ hpos (hle.trans hd2)
    (fun g => isCompact_Icc.inter_left (hΩ.closed g)) hEb (fun _ _ h => h.1)
    (show (0:ℝ)∈E 0 from ⟨hΩ.origin,by constructor <;> linarith⟩) hσ hgen
  exact hb.trans (by linarith)


/-- Restrict to a subgroup containing the actual target. -/
theorem restrict_admissible {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν)
    (H : AddSubgroup G) (hν : ν∈H) :
    TargetAdmissible (fun g : H => Ω g) ⟨ν,hν⟩ := by
  exact ⟨fun g t ht => hΩ.nonnegative g t ht,fun g => hΩ.closed g,
    hΩ.origin,fun g h s t hs ht => hΩ.additive g h s t hs ht,hΩ.avoids⟩

/-- Normalization change for actual prefixes supported in H. -/
theorem restrict_mass {Ω : G → Set ℝ} (H : AddSubgroup G)
    [Fintype H] {d : ℝ} (hs : ∀ g, (Ω g ∩ Icc 0 d).Nonempty → g∈H) :
    prefixMass Ω d = (Fintype.card H:ℝ)/(Fintype.card G:ℝ)*
      prefixMass (fun g : H => Ω g) d := by
  classical
  have hz : ∀ g, g∉H → intervalMass (Ω g) d=0 := by
    intro g hg
    have he : Ω g ∩ Icc 0 d=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun t ht => hg (hs g ⟨t,ht⟩))
    simp [intervalMass,he]
  have he : (∑ g : G, intervalMass (Ω g) d) = ∑ g : H, intervalMass (Ω g) d := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun g : G => g∈H) (fun g => intervalMass (Ω g) d)
    have hh0 : (∑ g : {g : G // g∉H}, intervalMass (Ω g) d)=0 :=
      Finset.sum_eq_zero (fun g _ => hz g g.2)
    rw [hh0,add_zero] at hh
    exact hh.symm.trans (Finset.sum_congr (by ext; simp) (by intros; rfl))
  unfold prefixMass
  rw [he]
  have hn : (Fintype.card H:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- A genuine target in the actual generated prefix support has one-third density. -/
theorem target_in_support_bound {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0<d) (hd2 : d ≤ 1/2)
    (hν : ν∈AddSubgroup.closure {g | (Ω g ∩ Icc 0 d).Nonempty}) :
    prefixMass Ω d ≤ d/3 := by
  classical
  let H := AddSubgroup.closure {g | (Ω g ∩ Icc 0 d).Nonempty}
  letI : Fintype H := Fintype.ofFinite H
  have hgen : AddSubgroup.closure {g : H | (Ω g ∩ Icc 0 d).Nonempty}=⊤ :=
    AddSubgroup.closure_preimage_eq_top _
  have hb := generating_prefix_bound (restrict_admissible hΩ H hν) hd hd2 hgen
  rw [restrict_mass H (fun g hg => AddSubgroup.subset_closure hg)]
  have hcard : (Fintype.card H:ℝ) ≤ (Fintype.card G:ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective (fun g : H => (g:G)) Subtype.val_injective
  have hratio : (Fintype.card H:ℝ)/(Fintype.card G:ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr hcard
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    ((mul_le_mul_of_nonneg_right hratio (by linarith : 0 ≤ d/3)).trans_eq (one_mul _))

/-- Source capacity in any actual support subgroup, retaining the original denominator. -/
theorem support_capacity {Ω : G → Set ℝ} (H : AddSubgroup G)
    {d : ℝ} (hd : 0 ≤ d) (hs : ∀ g, (Ω g ∩ Icc 0 d).Nonempty → g∈H) :
    prefixMass Ω d ≤ d/(H.index:ℝ) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  have hn : (Fintype.card G:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hi : H.index≠0 := H.index_ne_zero_of_finite
  have hi' : (H.index:ℝ)≠0 := by exact_mod_cast hi
  have hc : (Fintype.card H:ℝ)*(H.index:ℝ)=(Fintype.card G:ℝ) := by
    exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using H.card_mul_index)
  rw [restrict_mass H hs]
  calc (Fintype.card H:ℝ)/(Fintype.card G:ℝ)*prefixMass (fun g : H => Ω g) d
      ≤ (Fintype.card H:ℝ)/(Fintype.card G:ℝ)*d :=
        mul_le_mul_of_nonneg_left (prefixMass_le _ hd) (by positivity)
    _ = d/(H.index:ℝ) := by field_simp; nlinarith

/-- Index two subgroups contain every double. -/
theorem double_mem_index_two (H : AddSubgroup G) (hH : H.index=2) (g : G) : 2 • g∈H := by
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hc : Fintype.card (G ⧸ H)=2 := by simpa [AddSubgroup.index,Nat.card_eq_fintype_card] using hH
  have hz : (2:ℕ) • (QuotientAddGroup.mk' H g)=0 := by
    rw [← hc]
    exact card_nsmul_eq_zero
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change (QuotientAddGroup.mk' H) (2 • g)=0
  rw [map_nsmul]
  exact hz

/-- A doubled target excludes the only support obstruction to the one-third bound. -/
theorem doubled_target_bound {Ω : G → Set ℝ} {ν : G} (hΩ : TargetAdmissible Ω ν)
    (hdouble : ∃ g : G, ν=2 • g) {d : ℝ} (hd : 0<d) (hd2 : d ≤ 1/2) :
    prefixMass Ω d ≤ d/3 := by
  classical
  let H := AddSubgroup.closure {g | (Ω g ∩ Icc 0 d).Nonempty}
  by_cases hν : ν∈H
  · exact target_in_support_bound hΩ hd hd2 hν
  have hi0 := H.index_ne_zero_of_finite
  have hi1 : H.index≠1 := by
    intro he
    exact hν ((H.index_eq_one.mp he) ▸ (show ν∈(⊤ : AddSubgroup G) from trivial))
  have hi2 : H.index≠2 := by
    intro he
    obtain ⟨g,hg⟩ := hdouble
    exact hν (hg ▸ double_mem_index_two H he g)
  have h3 : 3 ≤ H.index := by omega
  have hb := support_capacity H hd.le (fun g hg => AddSubgroup.subset_closure hg)
  exact hb.trans (div_le_div_of_nonneg_left hd.le (by norm_num) (by exact_mod_cast h3))
end CoreJiaOrdinaryThird
