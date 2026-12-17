module
public import W0Lean.WindowEstimates

@[expose] public section


/-! Stronger cutoff exclusion used by the single-band argument.
The strict cutoff 1+s is essential: equality is not asserted. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0ExtendedWindow
open Erdos361.W0RootOrbit Erdos361.W0CarrierAlgebra Erdos361.W0AnchorProjection
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0RootWindows Erdos361.W0WindowEstimates
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

theorem prefix_target_not_mem_extended (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) {t : ℝ} (ht : t<1+s) :
    project s σ (1,0) ∉ projectedPrefix Ω s σ t := by
  rintro ⟨x,g,hx,hxt,hproj⟩
  obtain ⟨v,hv,hvsum⟩ := (QuotientAddGroup.mk'_eq_mk' (AddSubgroup.zmultiples (s,σ))).mp hproj
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
  have htime : x+(k:ℝ)*s=1 := by
    have hh := congrArg Prod.fst hvsum
    simpa [Prod.smul_mk,zsmul_eq_mul] using hh
  have hlabel : g+k • σ=0 := congrArg Prod.snd hvsum
  have hkreal : (-1:ℝ)<k := by nlinarith
  have hkint : (-1:ℤ)<k := by exact_mod_cast hkreal
  have hk : 0≤k := by omega
  have hn : (k.toNat : ℤ)=k := Int.toNat_of_nonneg hk
  have hnreal : (k.toNat : ℝ)=(k:ℝ) := by exact_mod_cast hn
  have hnlabel : k.toNat • σ = k • σ := by
    calc k.toNat • σ = (k.toNat : ℤ) • σ := (natCast_zsmul σ k.toNat).symm
      _ = k • σ := congrArg (fun j : ℤ => j • σ) hn
  have hm := completed_additive hΩ hz hx
    (completed_contains hΩ _ (Erdos361.W0Model.multiple_mem hΩ hs k.toNat))
  rw [hnreal,hnlabel,htime,hlabel] at hm
  exact completed_avoids hm

theorem carrier_target_not_mem_extended {T s : ℝ} {σ : Q} {n : ℕ} (hn : 0<n)
    (hnT : n*s=T) (hnσ : n • σ=0) {Ω : Q → Set ℝ} (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) (hs0 : 0<s) (hs : s∈Ω σ)
    {t : ℝ} (ht : t<1+s) : ((↑(1:ℝ)):AddCircle T)∉windowCarrier T Ω s σ n t 0 := by
  rw [carrier_iff σ hn hnT hnσ,carrierMap_coe,window_eq_prefix hΩ hz hs0 hs]
  exact prefix_target_not_mem_extended hΩ hz hs0 hs ht

theorem window_sum_extended (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {s : ℝ} {σ : Q}
    (hs0 : 0<s) (hs : s∈Ω σ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (hxy : x+y<1+s) :
    (prefixMass (completed Ω) x-prefixMass (completed Ω) (x-s))+
      (prefixMass (completed Ω) y-prefixMass (completed Ω) (y-s)) ≤
      prefixMass (completed Ω) (x+y)-prefixMass (completed Ω) (x+y-s) := by
  let n := Fintype.card Q
  have hn : 0<n := Fintype.card_pos
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnσ : n • σ=0 := card_nsmul_eq_zero
  let T : ℝ := n*s
  have hT : 0<T := mul_pos hnr hs0
  letI : Fact (0<T) := ⟨hT⟩
  let C := windowCarrier T Ω s σ n x
  let D := windowCarrier T Ω s σ n y
  let Y := windowCarrier T Ω s σ n (x+y)
  have hm (t : ℝ) (q : Q) : MeasurableSet (windowCarrier T Ω s σ n t q) :=
    windowCarrier_measurable hΩ hs0 σ n rfl t q
  have hC : (0:AddCircle T)∈C 0 := carrier_zero hn rfl hnσ hΩ hz hs0 hs hx
  have hD : (0:AddCircle T)∈D 0 := carrier_zero hn rfl hnσ hΩ hz hs0 hs hy
  have hadd (g q : Q) (z w : AddCircle T) (hzc : z∈C g) (hwd : w∈D q) :
      z+w∈Y (g+q) := carrier_add hn rfl hnσ hΩ hz hs0 hs hzc hwd
  have hmiss : ((↑(1:ℝ)):AddCircle T)∉Y 0 :=
    carrier_target_not_mem_extended hn rfl hnσ hΩ hz hs0 hs hxy
  have hk := Erdos361.W0PeriodKneser.borel_missing_axis C D Y (hm x) (hm y)
    hC hD hadd ((↑(1:ℝ)):AddCircle T) hmiss
  dsimp only [C,D,Y] at hk
  rw [windowCarrier_mass hΩ hs0 σ n rfl x,
    windowCarrier_mass hΩ hs0 σ n rfl y,
    windowCarrier_mass hΩ hs0 σ n rfl (x+y),← mul_add] at hk
  exact (mul_le_mul_iff_right₀ (mul_pos hnr (card_pos' (Q := Q)))).mp hk


/-- Integer window iteration remains valid up to the strict extended cutoff. -/
theorem window_iterated_extended (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) {t : ℝ} (ht : 0≤t) (n : ℕ)
    (hnt : n*t<1+a) : n*normalizedWindow Ω a t≤normalizedWindow Ω a (n*t) := by
  induction n with
  | zero => simpa using window_nonneg (Ω := Ω) ha 0
  | succ n ih =>
    have hn : (n:ℝ)*t<1+a := by
      simp only [Nat.cast_add,Nat.cast_one] at hnt
      nlinarith
    have hs := window_sum_extended hΩ hz ha hroot
      (mul_nonneg (Nat.cast_nonneg n) ht) ht
      (by simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hnt)
    have hs' : normalizedWindow Ω a (n*t)+normalizedWindow Ω a t≤
        normalizedWindow Ω a (n*t+t) := by
      unfold normalizedWindow
      rw [← add_div]
      exact div_le_div_of_nonneg_right hs ha.le
    have hi := ih hn
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

/-- A prefix fitting in a single minimum-width strip has mass at most a/n. -/
theorem single_strip_prefix_strict (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a b : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hb : 0≤b) (hba : b≤2*a) (n : ℕ) (hn : 0<n) (hnb : n*b<1+a) :
    prefixMass (completed Ω) b≤a/(n:ℝ) := by
  have hm := (window_iterated_extended hΩ hz ha hroot hb n hnb).trans (window_le_one ha (n*b))
  have hz0 := mass_at_minimum hΩ ha2 hmin
  have hzero : prefixMass (completed Ω) (b-a)=0 := by
    apply le_antisymm _ (prefixMass_nonneg _ _)
    exact (prefixMass_mono _ (by linarith : b-a≤a)).trans_eq hz0
  unfold normalizedWindow at hm
  rw [hzero,sub_zero] at hm
  have hnreal : (0:ℝ)<n := by exact_mod_cast hn
  rw [le_div_iff₀ hnreal]
  have hp := (div_le_iff₀ ha).mp (show n*prefixMass (completed Ω) b/a≤1 by simpa [mul_div_assoc] using hm)
  nlinarith

/-- Continuity supplies the non-strict boundary n*b=1+a; it does not assert
that the projected target is absent at that boundary. -/
theorem single_strip_prefix (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a b : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hb : 0≤b) (hba : b≤2*a) (n : ℕ) (hn : 0<n) (hnb : n*b≤1+a) :
    prefixMass (completed Ω) b≤a/(n:ℝ) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  by_cases hbε : b≤ε
  · have hm := prefixMass_le (completed Ω) hb
    have hp : 0≤a/(n:ℝ) := by positivity
    linarith
  · have hb' : 0≤b-ε := by linarith
    have hnreal : (0:ℝ)<n := by exact_mod_cast hn
    have hp := single_strip_prefix_strict hΩ hz ha hroot ha2 hmin hb'
      (by linarith : b-ε≤2*a) n hn (by nlinarith)
    have hl := prefixMass_lipschitz (completed Ω) (d₁ := b-ε) (d₂ := b) (by linarith)
    linarith

/-- The first single-band estimate, uniform in every finite abelian label group. -/
theorem single_band_max_bound (hΩ : Admissible Ω)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a d : ℝ} {σ : Q}
    (ha : 0<a) (hroot : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t,t∈Ω g → 0<t → a≤t)
    (hd : 0≤d) (hd2 : d≤1/2) (hda : d≤2*a) (n : ℕ) (hn : 0<n) :
    prefixMass Ω d≤max (a/(n:ℝ)) (d-1/(n:ℝ)) := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  rw [← completed_mass hΩ hd2]
  by_cases hdcut : d≤(1+a)/(n:ℝ)
  · exact (single_strip_prefix hΩ hz ha hroot ha2 hmin hd hda n hn
      (by have hh := (le_div_iff₀ hnr).mp hdcut; nlinarith)).trans (le_max_left _ _)
  · have hb : (1+a)/(n:ℝ)≤d := le_of_not_ge hdcut
    have hp := single_strip_prefix hΩ hz ha hroot ha2 hmin (by positivity)
      (hb.trans hda) n hn (by field_simp; nlinarith)
    have hl := prefixMass_lipschitz (completed Ω) hb
    have he : a/(n:ℝ)+(d-(1+a)/(n:ℝ))=d-1/(n:ℝ) := by ring
    exact (show prefixMass (completed Ω) d≤d-1/(n:ℝ) by linarith).trans (le_max_right _ _)

end Erdos361.W0ExtendedWindow
