module
-- W8EX port: verbatim copy of `CoreJia.MixedGrowth` (port436), module/namespace renamed (tools/port.py).
public import CoreJia.MixedCosetGrowth
public import CoreJia.MixedPeriod
public import CoreJia.HalfDeficit

@[expose] public section

namespace CoreJia
end CoreJia
-- cj_merge: transitive imports that the original version of a replaced module brought

@[expose] public section


/-! L3 §3 mixed growth from the actual compact sources. The second source is
explicitly nonempty; the empty source would falsify the paper's literal bound. -/
noncomputable section
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace Shortcut.W8EX.CoreJia.MixedGrowth
open _root_.CoreJia
open HalfCarrier HalfPeriod HalfRescale HalfStabilizerQuotient HalfCosetReflection
open MixedEndpointLift MixedCosetGrowth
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

private theorem deficit_gain {T L : ℝ} [Fact (0 < T)] (σ : Q) {n : ℕ}
    (hn : 0 < n) (hnT : (n : ℝ) * L = T) (hnσ : n • σ = 0) (hL : 0 < L)
    (E A : Q → Set ℝ) (hEc : ∀ q, IsCompact (E q)) (hAc : ∀ q, IsCompact (A q))
    (hE : ∀ q, E q ⊆ Icc 0 L) (hA : ∀ q, A q ⊆ Icc 0 L)
    (hzero : (0 : ℝ) ∈ E 0) (hend : L ∈ E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty} = ⊤)
    (hAne : ∃ q, (A q).Nonempty)
    (hdef : Erdos361.W0CompactKneser.mass
      (Erdos361.W0CompactKneser.sumset (carrier (T := T) E L σ n) (carrier (T := T) A L σ n)) <
        Erdos361.W0CompactKneser.mass (carrier (T := T) E L σ n) +
        Erdos361.W0CompactKneser.mass (carrier (T := T) A L σ n))
    (hproper : support (carrier (T := T) E L σ n) + support (carrier (T :=
        T) A L σ n) ≠ Finset.univ) :
    RealFiniteGrowth.mass E+2*RealFiniteGrowth.mass A≤
      RealFiniteGrowth.mass (RealFiniteGrowth.sumset E A) := by
  classical
  let C := carrier (T := T) E L σ n
  let D := carrier (T := T) A L σ n
  let S := support C
  let R := support D
  let W := S+R
  let H := periodSubgroup W
  let P := RealFiniteGrowth.sumset E A
  have hCm : ∀ q,
      MeasurableSet (C q) := fun q => (carrier_compact E L σ n hEc q).isClosed.measurableSet
  have hDm : ∀ q,
      MeasurableSet (D q) := fun q => (carrier_compact A L σ n hAc q).isClosed.measurableSet
  have hS0 : 0∈S := (mem_support C 0).mpr ⟨0,carrier_zero E σ hn hnT hnσ hzero⟩
  have hSne : S.Nonempty := ⟨0,hS0⟩
  have hRne : R.Nonempty := by
    obtain ⟨g,x,hx⟩ := hAne
    exact ⟨g,(mem_support D g).mpr ⟨_,actual_point_mem_carrier A σ hn hnT hnσ hx⟩⟩
  have hWne : W.Nonempty := hSne.add hRne
  have hSgen : AddSubgroup.closure (S:Set Q)=⊤ := by
    apply top_unique
    rw [← hgen]
    apply AddSubgroup.closure_mono
    rintro g ⟨x,hx⟩
    exact (mem_support C g).mpr ⟨_,actual_point_mem_carrier E σ hn hnT hnσ hx⟩
  have hPsupport : support (carrier (T := T) P L σ n)=W := by
    change support (carrier (T := T) (RealFiniteGrowth.sumset E A) L σ n)=S+R
    rw [carrier_sum E A σ hn hnT hnσ,HalfCircleSaturation.support_sum]
  have hσH : σ∈H := by
    have hs := twist_mem_carrier_support_stabilizer P σ hn hnT hnσ
      (by rw [hPsupport]; exact hWne)
    rw [hPsupport] at hs
    exact (mem_periodSubgroup_iff W hWne σ).mpr hs
  have hoccE : occupied H E=quotientImage W S :=
    HalfDeficit.occupied_eq_quotient W E L σ hn hσH
  have hoccA : occupied H A=quotientImage W R :=
    HalfDeficit.occupied_eq_quotient W A L σ hn hσH
  have hoccP : occupied H P=quotientImage W W := by
    have hh := HalfDeficit.occupied_eq_quotient (T := T) W P L σ hn hσH
    rw [hPsupport] at hh
    exact hh
  have hcount : ((occupied H P).card:ℝ)+1=
      ((occupied H E).card:ℝ)+((occupied H A).card:ℝ) := by
    have hmpos : (0:ℝ)<W.addStab.card := by exact_mod_cast Finset.card_pos.mpr hWne.addStab
    have hc := MixedPeriod.mixed_deficit_exact_count C D hCm hDm hSne hRne hdef
    change W.card+W.addStab.card=(S+W.addStab).card+(R+W.addStab).card at hc
    have hWc := output_card W
    have hSc := saturation_card W S
    have hRc := saturation_card W R
    rw [← hoccP] at hWc
    rw [← hoccE] at hSc
    rw [← hoccA] at hRc
    have hcR : (W.card:ℝ)+(W.addStab.card:ℝ)=
        ((S+W.addStab).card:ℝ)+((R+W.addStab).card:ℝ) := by exact_mod_cast hc
    have hWR : (W.card:ℝ)=((occupied H P).card:ℝ)*(W.addStab.card:ℝ) := by exact_mod_cast hWc
    have hSR : ((S+W.addStab).card:ℝ)=((occupied H E).card:ℝ)*(W.addStab.card:ℝ) :=
        by exact_mod_cast hSc
    have hRR : ((R+W.addStab).card:ℝ)=((occupied H A).card:ℝ)*(W.addStab.card:ℝ) :=
        by exact_mod_cast hRc
    nlinarith
  obtain ⟨u,hu,v,hv,hnew⟩ := MixedPeriod.exists_new_coset S R hS0 hSgen hRne hproper
  let ub : Q ⧸ H := u
  let vb : Q ⧸ H := v
  let w : Q ⧸ H := ub+vb
  have huB : ub∈occupied H E := by rw [hoccE]; exact Finset.mem_image.mpr ⟨u,hu,rfl⟩
  have hvB : vb∈occupied H A := by rw [hoccA]; exact Finset.mem_image.mpr ⟨v,hv,rfl⟩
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
  have hPc : ∀ q,IsCompact (P q) := fun q =>
    isCompact_iUnion (fun g => (hEc g).add (hAc (q-g)))
  have hPb : ∀ q,P q⊆Icc 0 (2*L) := by
    intro q z hz
    obtain ⟨g,x,hx,y,hy,rfl⟩ := Set.mem_iUnion.mp hz
    have hb := hE _ hx
    have hc := hA _ hy
    constructor <;> linarith [hb.1,hb.2,hc.1,hc.2]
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
    change carrier (T := T) (RealFiniteGrowth.sumset E A) L σ n (s.out+(k:Q))=univ
    rw [carrier_sum E A σ hn hnT hnσ]
    rw [sumset_eq_of_deficit C D hCm hDm hdef]
    change (if s.out+(k:Q)∈W then univ else ∅)=univ
    simp only [hlabel,ite_true]
  have hbaseline (s : Q ⧸ H) (hs : s∈occupied H P) :
      L+cosetMass H A s≤cosetMass H P s :=
    coset_receiver_gain_of_full H hσH hn hnT hnσ hL P A
      (fun q => (hPc q).isClosed.measurableSet) hPb hA hbase hshift s (hfull s hs)
  have hNC := coset_sum_growth H E A hEc hAc hE hA huB hvB
  have hEhole := cosetMass_ge_total_holes H E hL.le hE huB
  have hAhole := cosetMass_ge_total_holes H A hL.le hA hvB
  have hzA : cosetMass H A w=0 := cosetMass_zero_of_not_occupied H A hwA
  let δ : ℝ := L-holeSum H E L-holeSum H A L
  have hstrong : L+cosetMass H A w+δ≤cosetMass H P w := by
    change cosetMass H E ub+cosetMass H A vb≤cosetMass H P w at hNC
    dsimp only [δ]
    linarith
  have houtside (s : Q ⧸ H) (hs : s∉occupied H P) : cosetMass H A s=0 := by
    apply cosetMass_zero_of_not_occupied H A
    intro ha
    apply hs
    simp only [occupied,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
    obtain ⟨g,t,hg,ht⟩ := ha
    exact ⟨g,t,hg,hbase _ ht⟩
  have hsum := sum_upgrade (occupied H P) (cosetMass H P) (cosetMass H A) L δ hwP
    (fun s => div_nonneg (Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)) (Nat.cast_nonneg _))
    houtside (fun s hs _ => hbaseline s hs) hstrong
  rw [sum_cosetMass H A,sum_cosetMass H P] at hsum
  have hHE := total_holes H E L
  have hHA := total_holes H A L
  have hpaid : ((occupied H P).card:ℝ)*L+δ=
      (Fintype.card (Q ⧸ H):ℝ)*(RealFiniteGrowth.mass E+RealFiniteGrowth.mass A) := by
    change holeSum H E L=_ at hHE
    change holeSum H A L=_ at hHA
    dsimp only [δ]
    have hcountL := congrArg (fun x : ℝ => x*L) hcount
    nlinarith
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Fintype.card_pos : 0<Fintype.card (Q ⧸ H)) :
    (0:ℝ)<Fintype.card (Q ⧸ H))).mp
  nlinarith


omit [DecidableEq Q] in
/-- Complete mixed growth for aligned actual compact sources. The second
source is required nonempty, while every zero-measure source fibre is allowed.
The generating labels are all actual nonempty E-fibres. -/
theorem mixed_growth_aligned {L : ℝ} (hL : 0<L) (E A : Q → Set ℝ)
    (hEc : ∀ q,IsCompact (E q)) (hAc : ∀ q,IsCompact (A q))
    (hE : ∀ q,E q⊆Icc 0 L) (hA : ∀ q,A q⊆Icc 0 L)
    (hzero : (0:ℝ)∈E 0) {σ : Q} (hend : L∈E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty}=⊤)
    (hAne : ∃ q,(A q).Nonempty) :
    min (RealFiniteGrowth.mass E+2*RealFiniteGrowth.mass A)
      (L+RealFiniteGrowth.mass A)≤RealFiniteGrowth.mass (RealFiniteGrowth.sumset E A) := by
  classical
  let n : ℕ := Fintype.card Q
  have hn : 0<n := Fintype.card_pos
  let T : ℝ := (n:ℝ)*L
  let : Fact (0<T) := ⟨mul_pos (Nat.cast_pos.mpr hn) hL⟩
  have hnσ : n•σ=0 := card_nsmul_eq_zero
  let C := carrier (T := T) E L σ n
  let D := carrier (T := T) A L σ n
  have hCm : ∀ q,
      MeasurableSet (C q) := fun q => (carrier_compact E L σ n hEc q).isClosed.measurableSet
  have hDm : ∀ q,
      MeasurableSet (D q) := fun q => (carrier_compact A L σ n hAc q).isClosed.measurableSet
  have hbase := mixed_gain σ hn rfl hnσ hL E A hEc hAc hE hA hzero hend
  by_cases hdef : mass (sumset C D)<mass C+mass D
  · by_cases hfull : ∀ q,sumset C D q=univ
    · have hf : ∀ q,circleOrbit T (RealFiniteGrowth.sumset E A) L σ n q=univ := by
        intro q
        apply (toUnit_full_iff _ _).mp
        change carrier (T := T) (RealFiniteGrowth.sumset E A) L σ n q=univ
        rw [carrier_sum E A σ hn rfl hnσ]
        exact hfull q
      rw [HalfEndpointSums.quotientMass_of_full σ hn rfl _ hf] at hbase
      exact (min_le_right _ _).trans hbase
    · have hproper : support C+support D≠Finset.univ := by
        intro he
        apply hfull
        intro q
        rw [sumset_eq_of_deficit C D hCm hDm hdef]
        have hq : q∈support C+support D := by rw [he]; exact Finset.mem_univ _
        simp only [hq,ite_true]
      exact (min_le_left _ _).trans
        (deficit_gain σ hn rfl hnσ hL E A hEc hAc hE hA hzero hend hgen hAne hdef hproper)
  · have hq : (0:ℝ)<Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
    have hME := source_mass_identity (T := T) E σ hn rfl hL
      (fun q => (hEc q).isClosed.measurableSet) hE
    have hMA := source_mass_identity (T := T) A σ hn rfl hL
      (fun q => (hAc q).isClosed.measurableSet) hA
    rw [quotientMass_eq_unit_mass _ σ hn rfl,carrier_sum E A σ hn rfl hnσ] at hbase
    change L*mass (sumset C D)/(Fintype.card Q:ℝ)+RealFiniteGrowth.mass A≤
      RealFiniteGrowth.mass (RealFiniteGrowth.sumset E A) at hbase
    have hb := mul_le_mul_of_nonneg_right hbase hq.le
    rw [add_mul,div_mul_cancel₀ _ hq.ne'] at hb
    have hc := mul_le_mul_of_nonneg_left (le_of_not_gt hdef) hL.le
    have hg : RealFiniteGrowth.mass E+2*RealFiniteGrowth.mass A≤
        RealFiniteGrowth.mass (RealFiniteGrowth.sumset E A) := by
      apply (mul_le_mul_iff_right₀ hq).mp
      nlinarith
    exact (min_le_left _ _).trans hg


omit [AddCommGroup Q] [DecidableEq Q] in
private theorem mass_translated (A : Q → Set ℝ) (b : ℝ) :
    RealFiniteGrowth.mass (fun q => translated (A q) b)=RealFiniteGrowth.mass A := by
  unfold RealFiniteGrowth.mass
  simp_rw [translated_volume]

omit [Fintype Q] [DecidableEq Q] in
private theorem sumset_translated_right (E A : Q → Set ℝ) (b : ℝ) (q : Q) :
    RealFiniteGrowth.sumset E (fun q => translated (A q) b) q=
      translated (RealFiniteGrowth.sumset E A q) b := by
  ext z
  constructor
  · intro hz
    obtain ⟨g,x,hx,y,hy,rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨w,hw,rfl⟩ := hy
    exact ⟨x+w,Set.mem_iUnion.mpr ⟨g,x,hx,w,hw,rfl⟩,by ring⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨g,x,hx,y,hy,rfl⟩ := Set.mem_iUnion.mp ht
    exact Set.mem_iUnion.mpr ⟨g,x,hx,y+b,⟨y,hy,rfl⟩,by ring⟩

omit [DecidableEq Q] in
/-- The full mixed bound for a second compact source in any real interval of
length L. Time translation preserves every source label and both masses. -/
theorem mixed_growth {L b : ℝ} (hL : 0<L) (E A : Q → Set ℝ)
    (hEc : ∀ q,IsCompact (E q)) (hAc : ∀ q,IsCompact (A q))
    (hE : ∀ q,E q⊆Icc 0 L) (hA : ∀ q,A q⊆Icc b (b+L))
    (hzero : (0:ℝ)∈E 0) {σ : Q} (hend : L∈E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty}=⊤)
    (hAne : ∃ q,(A q).Nonempty) :
    min (RealFiniteGrowth.mass E+2*RealFiniteGrowth.mass A)
      (L+RealFiniteGrowth.mass A)≤RealFiniteGrowth.mass (RealFiniteGrowth.sumset E A) := by
  let B : Q → Set ℝ := fun q => translated (A q) (-b)
  have hBc : ∀ q,IsCompact (B q) := fun q => (hAc q).image (by fun_prop)
  have hB : ∀ q,B q⊆Icc 0 L := by
    intro q x hx
    obtain ⟨y,hy,rfl⟩ := hx
    have hb := hA q hy
    constructor <;> dsimp only <;> linarith [hb.1,hb.2]
  have hBne : ∃ q,(B q).Nonempty := by
    obtain ⟨q,x,hx⟩ := hAne
    exact ⟨q,x+(-b),x,hx,rfl⟩
  have hm : RealFiniteGrowth.mass B=RealFiniteGrowth.mass A := mass_translated A (-b)
  have hs : RealFiniteGrowth.mass (RealFiniteGrowth.sumset E B)=
      RealFiniteGrowth.mass (RealFiniteGrowth.sumset E A) := by
    have he : RealFiniteGrowth.sumset E B=
        fun q => translated (RealFiniteGrowth.sumset E A q) (-b) :=
      funext (sumset_translated_right E A (-b))
    rw [he]
    exact mass_translated _ _
  simpa only [hm,hs] using mixed_growth_aligned hL E B hEc hBc hE hB hzero hend hgen hBne

omit [DecidableEq Q] in
/-- Time-diameter form of L3's mixed growth. The pairwise bound is exactly
that all actual times of A have diameter at most L. Actual nonemptiness is
explicit and cannot be dropped, even when mass A is zero. -/
theorem mixed_growth_of_time_diameter {L : ℝ} (hL : 0<L) (E A : Q → Set ℝ)
    (hEc : ∀ q,IsCompact (E q)) (hAc : ∀ q,IsCompact (A q))
    (hE : ∀ q,E q⊆Icc 0 L)
    (hdiam : ∀ g h x y,x∈A g → y∈A h → x-y≤L)
    (hzero : (0:ℝ)∈E 0) {σ : Q} (hend : L∈E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty}=⊤)
    (hAne : ∃ q,(A q).Nonempty) :
    min (RealFiniteGrowth.mass E+2*RealFiniteGrowth.mass A)
      (L+RealFiniteGrowth.mass A)≤RealFiniteGrowth.mass (RealFiniteGrowth.sumset E A) := by
  have hc : IsCompact (⋃ q : Q,A q) := isCompact_iUnion hAc
  have hne : (⋃ q : Q,A q).Nonempty := by
    obtain ⟨q,x,hx⟩ := hAne
    exact ⟨x,Set.mem_iUnion.mpr ⟨q,hx⟩⟩
  obtain ⟨b,hb⟩ := hc.exists_isLeast hne
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hb.1
  have hA : ∀ q,A q⊆Icc b (b+L) := by
    intro q x hx
    exact ⟨hb.2 (Set.mem_iUnion.mpr ⟨q,hx⟩),by linarith [hdiam q g x b hx hg]⟩
  exact mixed_growth hL E A hEc hAc hE hA hzero hend hgen hAne

end Shortcut.W8EX.CoreJia.MixedGrowth


