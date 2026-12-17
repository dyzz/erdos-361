module

public import Erdos361.Layered.Interface.MultiSourceAlgebra
public import Erdos361.Layered.Interface.GeneralEndpointLift
public import Erdos361.Layered.Interface.MultiKneser
public import Erdos361.Layered.Interface.MixedPeriod
public import Erdos361.Layered.Interface.HalfDeficit

@[expose] public section





/-! The continuous multi-source increment on the original real axis. Each
input is narrow, while its preceding sum may have arbitrarily many strips.
The proof uses the actual output period, one new occupied coset, finite
Kneser, and real growth in that coset. No Lev or growth oracle is assumed. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace CoreJia.MultiSourceGrowth
open MultiSourceAlgebra HalfCarrier HalfPeriod HalfRescale HalfStabilizerQuotient
open HalfCosetReflection MixedCosetGrowth MultiKneser
open Erdos361.W0RootOrbit Erdos361.W0CompactKneser
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

private theorem sum_upgrade {K : Type*} [Fintype K] (B : Finset K) (F G : K → ℝ)
    (L δ : ℝ) {w : K} (hw : w∈B) (hF : ∀ s,0≤F s)
    (hG : ∀ s,s∉B → G s=0)
    (hbase : ∀ s∈B,s≠w → L+G s≤F s) (hstrong : L+G w+δ≤F w) :
    (B.card:ℝ)*L+(∑ s : K,G s)+δ≤∑ s : K,F s := by
  classical
  have hsumG : (∑ s∈B,G s)=∑ s : K,G s :=
    Finset.sum_subset (Finset.subset_univ _) (fun s _ hs => hG s hs)
  have hs : (∑ s∈B,(L+G s+(if s=w then δ else 0)))≤∑ s∈B,F s := by
    apply Finset.sum_le_sum
    intro s hs
    by_cases he : s=w
    · subst s
      simpa only [ite_true] using hstrong
    · simpa only [he,ite_false,add_zero] using hbase s hs he
  have hl : (∑ s∈B,(L+G s+(if s=w then δ else 0)))=
      (B.card:ℝ)*L+(∑ s : K,G s)+δ := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hsumG]
    simp [hw]
  rw [hl] at hs
  exact hs.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun s _ _ => hF s))

omit [Fintype Q] [DecidableEq Q] in
/-- The same endpoint gain in any genuinely full output coset. Physical
width N is independent of the finite circle covering order n. -/
theorem coset_receiver_gain_of_full (H : AddSubgroup Q) [Fintype H]
    {T L : ℝ} [Fact (0<T)] {σ : Q} (hσ : σ∈H) {n : ℕ}
    (hn : 0<n) (hnT : (n:ℝ)*L=T) (hnσ : n•σ=0) (hL : 0<L)
    (P S : Q → Set ℝ) (hPm : ∀ q,MeasurableSet (P q))
    (hSm : ∀ q,MeasurableSet (S q)) (N : ℕ)
    (hP : ∀ q,P q⊆Icc 0 (((N+1:ℕ):ℝ)*L))
    (hS : ∀ q,S q⊆Icc 0 ((N:ℝ)*L))
    (hbase : ∀ q,S q⊆P q) (hshift : ∀ q x,x∈S q → x+L∈P (q+σ))
    (s : Q ⧸ H)
    (hfull : ∀ k : H,circleOrbit T P L σ n (s.out+(k:Q))=univ) :
    L+cosetMass H S s≤cosetMass H P s := by
  have hnH : n•(⟨σ,hσ⟩ : H)=0 := Subtype.ext (by simpa using hnσ)
  apply GeneralEndpointLift.receiver_gain_of_full (⟨σ,hσ⟩ : H) hn hnT hnH hL
    (slice H P s.out) (slice H S s.out)
    (fun _ => hPm _) (fun _ => hSm _) N (fun _ => hP _) (fun _ => hS _)
  · intro k x hx
    exact hbase _ hx
  · intro k x hx
    have hh := hshift (s.out+(k:Q)) x hx
    simpa only [slice,AddSubgroup.coe_add,add_assoc] using hh
  · intro k
    rw [circleOrbit_slice]
    exact hfull k

/-- Kneser in the genuine output period quotient counts the actual physical
occupied cosets of every source, including null fibres. -/
theorem occupied_list_kneser {T L : ℝ} [Fact (0<T)] (σ : Q) {n : ℕ}
    (hn : 0<n) (hnT : (n:ℝ)*L=T) (hnσ : n•σ=0)
    (As : List (Q → Set ℝ)) (hAs : As≠[])
    (hne : ∀ A∈As, ∃ q,(A q).Nonempty) (W : Finset Q)
    (hW : support (carrier (T:=T) (sumFamilies As) L σ n)=W)
    (hσ : σ∈periodSubgroup W) :
    (As.map (fun A => (occupied (periodSubgroup W) A).card)).sum+1≤
      (occupied (periodSubgroup W) (sumFamilies As)).card+As.length := by
  classical
  let Ks := As.map (fun A => support (carrier (T:=T) A L σ n))
  have hKs : sumSupports Ks=W := by
    have hs := support_sumFamilies (As.map (fun A => carrier (T:=T) A L σ n))
    rw [← carrier_sumFamilies σ hn hnT hnσ As hAs,hW] at hs
    simpa only [Ks,sumSupports,List.map_map,Function.comp_def] using hs.symm
  have hneKs : ∀ S∈Ks,S.Nonempty := by
    intro S hS
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hS
    obtain ⟨g,x,hx⟩ := hne A hA
    exact ⟨g,(mem_support _ g).mpr ⟨_,actual_point_mem_carrier A σ hn hnT hnσ hx⟩⟩
  have hWne : W.Nonempty := hKs ▸ sumSupports_nonempty Ks hneKs
  have hnebar : ∀ S∈Ks.map (quotientImage W),S.Nonempty := by
    intro S hS
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hS
    exact quotientImage_nonempty W R (hneKs R hR)
  have haper : (sumSupports (Ks.map (quotientImage W))).addStab=0 := by
    rw [← quotientImage_sumSupports,hKs]
    exact quotientImage_self_aperiodic W hWne
  have hk := aperiodic_sum_bound (Ks.map (quotientImage W)) hnebar haper
  rw [← quotientImage_sumSupports,hKs] at hk
  simp only [Ks,List.map_map,Function.comp_def,List.length_map] at hk
  have hocc (A : Q → Set ℝ) := HalfDeficit.occupied_eq_quotient (T:=T) W A L σ hn hσ
  have hoccP := hocc (sumFamilies As)
  rw [hW] at hoccP
  simp_rw [← hocc] at hk
  rw [← hoccP] at hk
  exact hk

private theorem saturated_proper_gain {T L : ℝ} [Fact (0<T)] (σ : Q) {n : ℕ}
    (hn : 0<n) (hnT : (n:ℝ)*L=T) (hnσ : n•σ=0) (hL : 0<L)
    (E : Q → Set ℝ) (As : List (Q → Set ℝ))
    (hEc : ∀ q,IsCompact (E q)) (hAc : ∀ A∈As, ∀ q,IsCompact (A q))
    (hE : ∀ q,E q⊆Icc 0 L) (hA : ∀ A∈As, ∀ q,A q⊆Icc 0 L)
    (hzero : (0:ℝ)∈E 0) (hend : L∈E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty}=⊤)
    (hne : ∀ A∈As, ∃ q,(A q).Nonempty)
    (hsat : ∀ q,carrier (T:=T) (sumFamilies (E::As)) L σ n q=univ ∨
      carrier (T:=T) (sumFamilies (E::As)) L σ n q=∅)
    (hproper : support (carrier (T:=T) (sumFamilies (E::As)) L σ n)≠Finset.univ) :
    RealFiniteGrowth.mass (sumFamilies As)+
      (RealFiniteGrowth.mass E+(As.map RealFiniteGrowth.mass).sum)≤
      RealFiniteGrowth.mass (sumFamilies (E::As)) := by
  classical
  let A := sumFamilies As
  let P := sumFamilies (E::As)
  let C := carrier (T:=T) E L σ n
  let D := carrier (T:=T) A L σ n
  let S := support C
  let R := support D
  let W := S+R
  let H := periodSubgroup W
  have hallc : ∀ B∈E::As, ∀ q,IsCompact (B q) := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hEc
    · exact hAc B hB
  have hallb : ∀ B∈E::As, ∀ q,B q⊆Icc 0 L := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hE
    · exact hA B hB
  have hallne : ∀ B∈E::As, ∃ q,(B q).Nonempty := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨0,0,hzero⟩
    · exact hne B hB
  have hAc' : ∀ q,IsCompact (A q) := sumFamilies_compact As hAc
  have hPc : ∀ q,IsCompact (P q) := sumFamilies_compact (E::As) hallc
  have hAb : ∀ q,A q⊆Icc 0 ((As.length:ℝ)*L) := sumFamilies_bound As hA
  have hPb : ∀ q,P q⊆Icc 0 (((As.length+1:ℕ):ℝ)*L) := sumFamilies_bound (E::As) hallb
  have hS0 : 0∈S := (mem_support C 0).mpr ⟨0,carrier_zero E σ hn hnT hnσ hzero⟩
  have hSne : S.Nonempty := ⟨0,hS0⟩
  have hRne : R.Nonempty := by
    obtain ⟨g,x,hx⟩ := sumFamilies_nonempty As hne
    exact ⟨g,(mem_support D g).mpr ⟨_,actual_point_mem_carrier A σ hn hnT hnσ hx⟩⟩
  have hWne : W.Nonempty := hSne.add hRne
  have hSgen : AddSubgroup.closure (S:Set Q)=⊤ := by
    apply top_unique
    rw [← hgen]
    apply AddSubgroup.closure_mono
    rintro g ⟨x,hx⟩
    exact (mem_support C g).mpr ⟨_,actual_point_mem_carrier E σ hn hnT hnσ hx⟩
  have hPsupport : support (carrier (T:=T) P L σ n)=W := by
    change support (carrier (T:=T) (RealFiniteGrowth.sumset E A) L σ n)=S+R
    rw [carrier_sum E A σ hn hnT hnσ,HalfCircleSaturation.support_sum]
  have hσH : σ∈H := by
    have hs := twist_mem_carrier_support_stabilizer P σ hn hnT hnσ
      (by rw [hPsupport]; exact hWne)
    rw [hPsupport] at hs
    exact (mem_periodSubgroup_iff W hWne σ).mpr hs
  have hoccA : occupied H A=quotientImage W R :=
    HalfDeficit.occupied_eq_quotient W A L σ hn hσH
  have hoccP : occupied H P=quotientImage W W := by
    have hh := HalfDeficit.occupied_eq_quotient (T:=T) W P L σ hn hσH
    rw [hPsupport] at hh
    exact hh
  have hcount := occupied_list_kneser σ hn hnT hnσ (E::As) (by simp) hallne W hPsupport hσH
  have hcountR : ((E::As).map (fun B => ((occupied H B).card:ℝ))).sum+1≤
      ((occupied H P).card:ℝ)+((E::As).length:ℝ) := by
    have hcast (Bs : List (Q → Set ℝ)) :
        (((Bs.map (fun B => (occupied H B).card)).sum:ℕ):ℝ)=
          (Bs.map (fun B => ((occupied H B).card:ℝ))).sum := by
      induction Bs with
      | nil => simp
      | cons B Bs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    have hh : ((((E::As).map (fun B => (occupied H B).card)).sum:ℕ):ℝ)+1≤
        ((occupied H P).card:ℝ)+((E::As).length:ℝ) := by exact_mod_cast hcount
    rwa [hcast] at hh
  have hproperW : S+R≠Finset.univ := by rwa [hPsupport] at hproper
  obtain ⟨u,hu,v,hv,hnew⟩ := MixedPeriod.exists_new_coset S R hS0 hSgen hRne hproperW
  let w : Q ⧸ H := (u : Q ⧸ H)+(v : Q ⧸ H)
  have hwP : w∈occupied H P := by
    rw [hoccP]
    exact Finset.mem_image.mpr ⟨u+v,Finset.mem_add.mpr ⟨u,hu,v,hv,rfl⟩,
      map_add (QuotientAddGroup.mk' H) u v⟩
  have hwA : w∉occupied H A := by
    rw [hoccA]
    intro hw
    apply hnew
    apply (mem_saturation_iff W R hWne (u+v)).mpr
    change QuotientAddGroup.mk' H (u+v)∈quotientImage W R
    have he : QuotientAddGroup.mk' H (u+v)=w := map_add (QuotientAddGroup.mk' H) u v
    rw [he]
    exact hw
  have hbase : ∀ q,A q⊆P q := by
    intro q x hx
    exact Set.mem_iUnion.mpr ⟨0,0,hzero,x,by simpa using hx,zero_add _⟩
  have hshift : ∀ q x,x∈A q → x+L∈P (q+σ) := by
    intro q x hx
    exact Set.mem_iUnion.mpr ⟨σ,L,hend,x,by simpa using hx,add_comm _ _⟩
  have hfull (s : Q ⧸ H) (hs : s∈occupied H P) (k : H) :
      circleOrbit T P L σ n (s.out+(k:Q))=univ := by
    have hk0 : QuotientAddGroup.mk' H (k:Q)=0 := (QuotientAddGroup.eq_zero_iff _).mpr k.property
    have hmk : QuotientAddGroup.mk' H (s.out+(k:Q))=s := by
      rw [map_add,hk0,add_zero]
      exact Quotient.out_eq' s
    have hlabel : s.out+(k:Q)∈W := by
      have he := (mem_saturation_iff W W hWne (s.out+(k:Q))).mpr
        (by rw [hmk,← hoccP]; exact hs)
      simpa only [Finset.add_addStab] using he
    apply (toUnit_full_iff _ _).mp
    change carrier (T:=T) P L σ n (s.out+(k:Q))=univ
    rw [saturated_eq_support _ hsat,hPsupport]
    simp only [hlabel,ite_true]
  have hbaseline (s : Q ⧸ H) (hs : s∈occupied H P) :
      L+cosetMass H A s≤cosetMass H P s :=
    coset_receiver_gain_of_full H hσH hn hnT hnσ hL P A
      (fun q => (hPc q).isClosed.measurableSet) (fun q => (hAc' q).isClosed.measurableSet)
      As.length hPb hAb hbase hshift s (hfull s hs)
  have hNC := coset_sum_lower H (E::As) hL.le hallc hallb hwP
  have hzA : cosetMass H A w=0 := cosetMass_zero_of_not_occupied H A hwA
  let δ : ℝ := ((E::As).map (fun B => L-holeSum H B L)).sum-L
  have hstrong : L+cosetMass H A w+δ≤cosetMass H P w := by
    dsimp only [δ]
    linarith
  have houtside (s : Q ⧸ H) (hs : s∉occupied H P) : cosetMass H A s=0 := by
    apply cosetMass_zero_of_not_occupied H A
    intro ha
    apply hs
    obtain ⟨g,t,hg,ht⟩ := (mem_occupied H A s).mp ha
    exact (mem_occupied H P s).mpr ⟨g,t,hg,hbase _ ht⟩
  have hsum := sum_upgrade (occupied H P) (cosetMass H P) (cosetMass H A) L δ hwP
    (fun s => div_nonneg (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (Nat.cast_nonneg _))
    houtside (fun s hs _ => hbaseline s hs) hstrong
  rw [sum_cosetMass H A,sum_cosetMass H P] at hsum
  have hid := holes_list_identity H (E::As) L
  have hpaid : (Fintype.card (Q ⧸ H):ℝ)*
      (RealFiniteGrowth.mass E+(As.map RealFiniteGrowth.mass).sum)≤
      ((occupied H P).card:ℝ)*L+δ := by
    have hc := mul_le_mul_of_nonneg_right hcountR hL.le
    dsimp only [δ]
    rw [hid]
    simp only [List.map_cons,List.sum_cons] at *
    nlinarith
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Fintype.card_pos : 0<Fintype.card (Q ⧸ H)) :
    (0:ℝ)<Fintype.card (Q ⧸ H))).mp
  nlinarith

/-- Complete continuous multi-source increment. Every source has its own
actual points and width at most L; their aggregate is allowed arbitrary
finite width. Only E must contain both endpoints and generate the labels. -/
theorem multi_increment {L : ℝ} (hL : 0<L) (E : Q → Set ℝ)
    (As : List (Q → Set ℝ)) (hEc : ∀ q,IsCompact (E q))
    (hAc : ∀ A∈As, ∀ q,IsCompact (A q)) (hE : ∀ q,E q⊆Icc 0 L)
    (hA : ∀ A∈As, ∀ q,A q⊆Icc 0 L)
    (hzero : (0:ℝ)∈E 0) {σ : Q} (hend : L∈E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty}=⊤)
    (hne : ∀ A∈As, ∃ q,(A q).Nonempty) :
    RealFiniteGrowth.mass (sumFamilies As)+
      min L (RealFiniteGrowth.mass E+(As.map RealFiniteGrowth.mass).sum)≤
      RealFiniteGrowth.mass (sumFamilies (E::As)) := by
  classical
  let n : ℕ := Fintype.card Q
  have hn : 0<n := Fintype.card_pos
  let T : ℝ := (n:ℝ)*L
  let : Fact (0<T) := ⟨mul_pos (Nat.cast_pos.mpr hn) hL⟩
  have hnσ : n•σ=0 := card_nsmul_eq_zero
  let A := sumFamilies As
  let P := sumFamilies (E::As)
  let Cs := (E::As).map (fun B => carrier (T:=T) B L σ n)
  have hallc : ∀ B∈E::As, ∀ q,IsCompact (B q) := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hEc
    · exact hAc B hB
  have hallb : ∀ B∈E::As, ∀ q,B q⊆Icc 0 L := by
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact hE
    · exact hA B hB
  have hAc' : ∀ q,IsCompact (A q) := sumFamilies_compact As hAc
  have hPc : ∀ q,IsCompact (P q) := sumFamilies_compact (E::As) hallc
  have hAb : ∀ q,A q⊆Icc 0 ((As.length:ℝ)*L) := sumFamilies_bound As hA
  have hPb : ∀ q,P q⊆Icc 0 (((As.length+1:ℕ):ℝ)*L) := sumFamilies_bound (E::As) hallb
  have hbase : ∀ q,A q⊆P q := by
    intro q x hx
    exact Set.mem_iUnion.mpr ⟨0,0,hzero,x,by simpa using hx,zero_add _⟩
  have hshift : ∀ q x,x∈A q → x+L∈P (q+σ) := by
    intro q x hx
    exact Set.mem_iUnion.mpr ⟨σ,L,hend,x,by simpa using hx,add_comm _ _⟩
  have hb := GeneralEndpointLift.receiver_gain σ hn rfl hnσ hL P A
    (fun q => (hPc q).isClosed.measurableSet) (fun q => (hAc' q).isClosed.measurableSet)
    As.length hPb hAb hbase hshift
  have hCP : carrier (T:=T) P L σ n=sumFamilies Cs :=
    carrier_sumFamilies σ hn rfl hnσ (E::As) (by simp)
  by_cases hdef : mass (carrier (T:=T) P L σ n)<(Cs.map mass).sum
  · have hCc : ∀ C∈Cs, ∀ q,IsCompact (C q) := by
      intro C hC
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hC
      exact carrier_compact B L σ n (hallc B hB)
    have hsat : ∀ q,carrier (T:=T) P L σ n q=univ ∨ carrier (T:=T) P L σ n q=∅ := by
      rw [hCP]
      apply circle_deficit_saturated Cs hCc
      rwa [← hCP]
    by_cases hfull : ∀ q,carrier (T:=T) P L σ n q=univ
    · have hfull' : ∀ q,circleOrbit T P L σ n q=univ := fun q =>
        (toUnit_full_iff _ _).mp (hfull q)
      rw [HalfEndpointSums.quotientMass_of_full σ hn rfl P hfull'] at hb
      have hm : min L (RealFiniteGrowth.mass E+(As.map RealFiniteGrowth.mass).sum)≤L := min_le_left _ _
      change RealFiniteGrowth.mass A+_≤RealFiniteGrowth.mass P
      linarith
    · have hproper : support (carrier (T:=T) P L σ n)≠Finset.univ := by
        intro he
        apply hfull
        intro q
        rw [saturated_eq_support _ hsat,he]
        simp only [Finset.mem_univ,ite_true]
      have hg := saturated_proper_gain σ hn rfl hnσ hL E As hEc hAc hE hA
        hzero hend hgen hne hsat hproper
      have hm := min_le_right L (RealFiniteGrowth.mass E+(As.map RealFiniteGrowth.mass).sum)
      linarith
  · have hq : (0:ℝ)<Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
    have hid := carrier_list_mass_identity (T:=T) σ hn rfl hL (E::As) hallc hallb
    have hid' : L*(Cs.map mass).sum=(Fintype.card Q:ℝ)*
        (RealFiniteGrowth.mass E+(As.map RealFiniteGrowth.mass).sum) := by
      simpa only [Cs,List.map_map,Function.comp_def,List.map_cons,List.sum_cons] using hid
    rw [quotientMass_eq_unit_mass P σ hn rfl] at hb
    have hb' := mul_le_mul_of_nonneg_right hb hq.le
    rw [add_mul,div_mul_cancel₀ _ hq.ne'] at hb'
    have hc := mul_le_mul_of_nonneg_left (le_of_not_gt hdef) hL.le
    have hg : RealFiniteGrowth.mass A+
        (RealFiniteGrowth.mass E+(As.map RealFiniteGrowth.mass).sum)≤RealFiniteGrowth.mass P := by
      apply (mul_le_mul_iff_right₀ hq).mp
      nlinarith
    have hm := min_le_right L (RealFiniteGrowth.mass E+(As.map RealFiniteGrowth.mass).sum)
    change RealFiniteGrowth.mass A+_≤RealFiniteGrowth.mass P
    linarith

/-- The repeated-source increment H1, including the genuine empty word. -/
theorem repeated_increment {L : ℝ} (hL : 0<L) (E : Q → Set ℝ)
    (hEc : ∀ q,IsCompact (E q)) (hE : ∀ q,E q⊆Icc 0 L)
    (hzero : (0:ℝ)∈E 0) {σ : Q} (hend : L∈E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty}=⊤) (k : ℕ) :
    RealFiniteGrowth.mass (sumFamilies (List.replicate k E))+
      min L (((k+1:ℕ):ℝ)*RealFiniteGrowth.mass E)≤
      RealFiniteGrowth.mass (sumFamilies (List.replicate (k+1) E)) := by
  have hc : ∀ A∈List.replicate k E, ∀ q,IsCompact (A q) := by
    intro A hA
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hA
    exact hEc
  have hb : ∀ A∈List.replicate k E, ∀ q,A q⊆Icc 0 L := by
    intro A hA
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hA
    exact hE
  have hn : ∀ A∈List.replicate k E, ∃ q,(A q).Nonempty := by
    intro A hA
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hA
    exact ⟨0,0,hzero⟩
  have h := multi_increment hL E (List.replicate k E) hEc hc hE hb hzero hend hgen hn
  have he : RealFiniteGrowth.mass E+
      ((List.replicate k E).map RealFiniteGrowth.mass).sum=((k+1:ℕ):ℝ)*RealFiniteGrowth.mass E := by
    simp only [List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [he] at h
  simpa only [List.replicate_succ] using h

/-- The actual mixed repeated increment MG. The last source A is required
nonempty, with no positive-mass assumption and no change of labels. -/
theorem mixed_repeated_increment {L : ℝ} (hL : 0<L) (E A : Q → Set ℝ)
    (hEc : ∀ q,IsCompact (E q)) (hAc : ∀ q,IsCompact (A q))
    (hE : ∀ q,E q⊆Icc 0 L) (hA : ∀ q,A q⊆Icc 0 L)
    (hzero : (0:ℝ)∈E 0) {σ : Q} (hend : L∈E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty}=⊤)
    (hAne : ∃ q,(A q).Nonempty) (k : ℕ) :
    RealFiniteGrowth.mass (sumFamilies (List.replicate k E++[A]))+
      min L (RealFiniteGrowth.mass A+((k+1:ℕ):ℝ)*RealFiniteGrowth.mass E)≤
      RealFiniteGrowth.mass (sumFamilies (List.replicate (k+1) E++[A])) := by
  have hmem (B : Q → Set ℝ) (hB : B∈List.replicate k E++[A]) : B=E ∨ B=A := by
    rcases List.mem_append.mp hB with hB | hB
    · exact Or.inl (List.mem_replicate.mp hB).2
    · exact Or.inr (List.mem_singleton.mp hB)
  have hc : ∀ B∈List.replicate k E++[A], ∀ q,IsCompact (B q) := by
    intro B hB
    rcases hmem B hB with rfl | rfl
    · exact hEc
    · exact hAc
  have hb : ∀ B∈List.replicate k E++[A], ∀ q,B q⊆Icc 0 L := by
    intro B hB
    rcases hmem B hB with rfl | rfl
    · exact hE
    · exact hA
  have hn : ∀ B∈List.replicate k E++[A], ∃ q,(B q).Nonempty := by
    intro B hB
    rcases hmem B hB with rfl | rfl
    · exact ⟨0,0,hzero⟩
    · exact hAne
  have h := multi_increment hL E (List.replicate k E++[A]) hEc hc hE hb hzero hend hgen hn
  have he : RealFiniteGrowth.mass E+
      ((List.replicate k E++[A]).map RealFiniteGrowth.mass).sum=
        RealFiniteGrowth.mass A+((k+1:ℕ):ℝ)*RealFiniteGrowth.mass E := by
    simp only [List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.sum_append,
      List.sum_replicate,List.sum_cons,List.sum_nil,add_zero,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [he] at h
  simpa only [List.replicate_succ,List.cons_append] using h

end CoreJia.MultiSourceGrowth

#print axioms CoreJia.MultiSourceGrowth.coset_receiver_gain_of_full
#print axioms CoreJia.MultiSourceGrowth.occupied_list_kneser
#print axioms CoreJia.MultiSourceGrowth.multi_increment
#print axioms CoreJia.MultiSourceGrowth.repeated_increment
#print axioms CoreJia.MultiSourceGrowth.mixed_repeated_increment
