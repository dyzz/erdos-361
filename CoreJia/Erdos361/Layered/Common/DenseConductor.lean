module
public import Erdos361.Layered.Common.Deficit

@[expose] public section


/-!
# The half-density ray

* `prefix_positive_point`: a family of positive prefix mass has a point of positive time;
* `CoreJiaOrdinaryThird.restrict_mass`, `support_capacity`: the mass of a prefix whose labels lie in
  a subgroup;
* `ray_of_strict_half_density`: if `μ(D;d) > d/2`, then `D` is full from `2(d - μ(D;d))` on.  The
  labels of `D[d]` generate the group, so the deficit bound applies and gives `t - μ(D;t) ≤ d - μ(D;d)`
  for every `t`; a missing point of time `t` would give `t/2 ≤ d - μ(D;d)`.
-/

noncomputable section
open Set MeasureTheory
open Erdos361.W0Contract Erdos361.W0Foundations

namespace CoreJiaOrdinaryThird
variable {G : Type*} [Fintype G] [AddCommGroup G]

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

end CoreJiaOrdinaryThird

namespace CoreJia.DenseConductor
open CoreJia.RealFiniteGrowth
variable {Q : Type*} [Fintype Q]

/-- Positive original prefix mass has a genuine positive-time source. -/
theorem prefix_positive_point (D : Q → Set ℝ) {d : ℝ}
    (hp : 0 < prefixMass D d) :
    ∃ (g : Q) (t : ℝ), t ∈ D g ∧ 0 < t ∧ t ≤ d := by
  classical
  by_contra hn
  have hsub (g : Q) : D g ∩ Icc 0 d ⊆ ({0} : Set ℝ) := by
    intro t ht
    have hnot : ¬ 0 < t := fun h => hn ⟨g, t, ht.1, h, ht.2.2⟩
    exact Set.mem_singleton_iff.mpr (le_antisymm (le_of_not_gt hnot) ht.2.1)
  have hz (g : Q) : intervalMass (D g) d = 0 := by
    have hm : volume (D g ∩ Icc 0 d) ≤ volume ({0} : Set ℝ) := measure_mono (hsub g)
    have hm0 : volume (D g ∩ Icc 0 d) = 0 :=
      le_antisymm (by simpa using hm) bot_le
    simp [intervalMass, hm0]
  have : prefixMass D d = 0 := by simp [prefixMass, hz]
  linarith

/-- **Half-density ray.** -/
theorem ray_of_strict_half_density [AddCommGroup Q] (D : Q → Set ℝ)
    (hzero : (0 : ℝ) ∈ D 0) (hclosed : ∀ q, IsClosed (D q))
    (hadd : ∀ i j s t, s ∈ D i → t ∈ D j → s+t ∈ D (i+j))
    {d : ℝ} (hd : 0 < d) (hdense : d/2 < prefixMass D d) :
    ∀ h, Ici (2*(d-prefixMass D d)) ⊆ D h := by
  have hb : 0 < prefixMass D d := by linarith
  have hbd := prefixMass_le D hd.le
  -- a proper subgroup contributes at most `d/2`
  have hgen : AddSubgroup.closure {q | (D q ∩ Icc 0 d).Nonempty} = ⊤ := by
    by_contra hne
    have h0 := AddSubgroup.index_ne_zero_of_finite
      (H := AddSubgroup.closure {q | (D q ∩ Icc 0 d).Nonempty})
    have h1 := mt AddSubgroup.index_eq_one.mp hne
    have h2 := CoreJiaOrdinaryThird.support_capacity (Ω := D)
      (AddSubgroup.closure {q | (D q ∩ Icc 0 d).Nonempty}) hd.le
      fun g hg => AddSubgroup.subset_closure hg
    have h3 : 2 ≤ (AddSubgroup.closure {q | (D q ∩ Icc 0 d).Nonempty}).index := by omega
    have h4 : (2 : ℝ) ≤ (AddSubgroup.closure {q | (D q ∩ Icc 0 d).Nonempty}).index := by
      exact_mod_cast h3
    linarith [div_le_div_of_nonneg_left hd.le two_pos h4]
  -- the deficit is at most `Φ_b(d - b) = d - b`
  have hdef (t : ℝ) : t - prefixMass D t ≤ d - prefixMass D d := by
    obtain ⟨n, hn⟩ := CoreJia.Deficit.deficit_le_sum hzero hclosed hd hgen hb (fun _ => subset_rfl)
      hadd t
    refine (hn (fun q => D q ∩ Icc 0 d) (fun q => isCompact_Icc.inter_left (hclosed q))
      (fun _ => subset_rfl) ⟨0, 0, hzero, le_rfl, hd.le⟩).trans ?_
    have e : mass (fun q => D q ∩ Icc 0 d) = prefixMass D d := rfl
    rw [e]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      fun _ _ _ => le_max_left _ _).trans ?_
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => max_eq_left ?_]
    · rw [Nat.cast_zero, zero_mul, sub_zero, zero_add, max_eq_right (by linarith)]
    · have : (0 : ℝ) ≤ j * prefixMass D d := by positivity
      push_cast
      linarith
  intro h
  have hopen : Ioi (2*(d-prefixMass D d)) ⊆ D h := by
    intro t ht
    by_contra hmiss
    have h1 : 2*(d-prefixMass D d) < t := ht
    linarith [hdef t, CoreJia.Deficit.deficit_of_miss hclosed hadd (by linarith) hmiss]
  rw [← closure_Ioi]
  exact closure_minimal hopen (hclosed h)

end CoreJia.DenseConductor

#print axioms CoreJia.DenseConductor.ray_of_strict_half_density
