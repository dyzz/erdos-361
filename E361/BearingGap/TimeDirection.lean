module
public import BearingGap.RootWindows

@[expose] public section


/-! Time-direction sum inequalities for the actual Borel additive completion.
No closedness is imposed on the completion. Supremum/infimum approximation
replaces an assumption that the endpoints of a nonempty slice are attained. -/
noncomputable section
open MeasureTheory Set
namespace Erdos361.BearingTimeDirection
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
open Erdos361.BearingCompletion Erdos361.BearingReflectionMass Erdos361.BearingRootWindows
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {nu : Q}

/-- Null endpoints are sufficient: the open interior may have no model point. -/
theorem slice_empty (hΩ : TargetAdmissible Ω nu) {x y : ℝ} (hxy : x≤y)
    (he : ∀ g t, t∈Ioo x y → t∉completed Ω nu g) :
    prefixMass (completed Ω nu) y - prefixMass (completed Ω nu) x = 0 := by
  rw [slice_integral hΩ]
  have h : (∫ t in x..y, density Ω nu t) = ∫ _t in x..y, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hxy
    intro t ht
    have hh : ∀ g : Q, occupancy Ω nu g t = 0 := by
      intro g
      simp [occupancy,he g t ht]
    simp [density,hh]
  simpa using h

private theorem approximate_last (hΩ : TargetAdmissible Ω nu) {x y ε : ℝ} (hε : 0<ε)
    (hne : ∃ g t, t∈completed Ω nu g ∧ x≤t ∧ t≤y) :
    ∃ g a, a∈completed Ω nu g ∧ x≤a ∧ a≤y ∧
      prefixMass (completed Ω nu) y ≤ prefixMass (completed Ω nu) a + ε := by
  let S : Set ℝ := {t | x≤t ∧ t≤y ∧ ∃ g, t∈completed Ω nu g}
  have hS : S.Nonempty := by
    obtain ⟨g,t,ht,hx,hy⟩ := hne
    exact ⟨t,hx,hy,g,ht⟩
  have hbd : BddAbove S := ⟨y,fun _ ht => ht.2.1⟩
  have hx : x≤sSup S := by
    obtain ⟨t,ht⟩ := hS
    exact ht.1.trans (le_csSup hbd ht)
  have hy : sSup S≤y := csSup_le hS (fun _ ht => ht.2.1)
  have hgap := slice_empty hΩ hy (by
    intro g t ht hm
    have hi : t∈S := ⟨hx.trans ht.1.le,ht.2.le,g,hm⟩
    exact (not_le_of_gt ht.1) (le_csSup hbd hi))
  obtain ⟨a,ha,hclose⟩ := exists_lt_of_lt_csSup hS (show sSup S-ε<sSup S by linarith)
  obtain ⟨g,hg⟩ := ha.2.2
  refine ⟨g,a,hg,ha.1,ha.2.1,?_⟩
  have hl := prefixMass_lipschitz (completed Ω nu) (le_csSup hbd ha)
  linarith

private theorem approximate_first (hΩ : TargetAdmissible Ω nu) {x y ε : ℝ} (hε : 0<ε)
    (hne : ∃ g t, t∈completed Ω nu g ∧ x≤t ∧ t≤y) :
    ∃ g a, a∈completed Ω nu g ∧ x≤a ∧ a≤y ∧
      prefixMass (completed Ω nu) a ≤ prefixMass (completed Ω nu) x + ε := by
  let S : Set ℝ := {t | x≤t ∧ t≤y ∧ ∃ g, t∈completed Ω nu g}
  have hS : S.Nonempty := by
    obtain ⟨g,t,ht,hx,hy⟩ := hne
    exact ⟨t,hx,hy,g,ht⟩
  have hbd : BddBelow S := ⟨x,fun _ ht => ht.1⟩
  have hx : x≤sInf S := le_csInf hS (fun _ ht => ht.1)
  have hy : sInf S≤y := by
    obtain ⟨t,ht⟩ := hS
    exact (csInf_le hbd ht).trans ht.2.1
  have hgap := slice_empty hΩ hx (by
    intro g t ht hm
    have hi : t∈S := ⟨ht.1.le,ht.2.le.trans hy,g,hm⟩
    exact (not_le_of_gt ht.2) (csInf_le hbd hi))
  obtain ⟨a,ha,hclose⟩ := exists_lt_of_csInf_lt hS (show sInf S<sInf S+ε by linarith)
  obtain ⟨g,hg⟩ := ha.2.2
  refine ⟨g,a,hg,ha.1,ha.2.1,?_⟩
  have hl := prefixMass_lipschitz (completed Ω nu) (csInf_le hbd ha)
  linarith

/-- The time-direction inequality for two genuinely nonempty slices. The
translation labels are arbitrary; neither has to generate the finite group. -/
theorem slice_sum (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {x y u v : ℝ}
    (hA : ∃ g t, t∈completed Ω nu g ∧ x≤t ∧ t≤y)
    (hB : ∃ g t, t∈completed Ω nu g ∧ u≤t ∧ t≤v) :
    (prefixMass (completed Ω nu) y - prefixMass (completed Ω nu) x) +
      (prefixMass (completed Ω nu) v - prefixMass (completed Ω nu) u) ≤
      prefixMass (completed Ω nu) (y+v) - prefixMass (completed Ω nu) (x+u) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,a,ha,hxa,hay,hma⟩ := approximate_last hΩ (half_pos hε) hA
  obtain ⟨h,b,hb,hub,hbv,hmb⟩ := approximate_first hΩ (half_pos hε) hB
  have htA := slice_completed_anchor hΩ hz hb hxa
  have htB := slice_completed_anchor hΩ hz ha hbv
  have hlo := prefixMass_mono (completed Ω nu) (show x+u≤x+b by linarith)
  have hhi := prefixMass_mono (completed Ω nu) (show v+a≤y+v by linarith)
  have hab : b+a=a+b := add_comm _ _
  rw [hab] at htB
  linarith



theorem completed_multiple_mem (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {t : ℝ} {g : Q}
    (ht : t∈completed Ω nu g) (n : ℕ) : n*t∈completed Ω nu (n • g) := by
  induction n with
  | zero => simpa using completed_origin hΩ
  | succ n ih =>
    have h := completed_additive hΩ hz ih ht
    simpa [Nat.cast_add,Nat.cast_one,add_mul,add_nsmul] using h

/-- Iterated Minkowski sums, proved by iteration of the two-slice inequality.
There is no assumption that multiplication by n is injective on Q. -/
theorem slice_iterated (hΩ : TargetAdmissible Ω nu)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {x y : ℝ}
    (hA : ∃ g t, t∈completed Ω nu g ∧ x≤t ∧ t≤y) (n : ℕ) :
    n * (prefixMass (completed Ω nu) y - prefixMass (completed Ω nu) x) ≤
      prefixMass (completed Ω nu) (n*y) - prefixMass (completed Ω nu) (n*x) := by
  obtain ⟨g,t,ht,hxt,hty⟩ := hA
  induction n with
  | zero => simp
  | succ n ih =>
    have hB : ∃ h u, u∈completed Ω nu h ∧ n*x≤u ∧ u≤n*y :=
      ⟨n • g,n*t,completed_multiple_mem hΩ hz ht n,
        mul_le_mul_of_nonneg_left hxt (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hty (Nat.cast_nonneg n)⟩
    have hh := slice_sum hΩ hz hB ⟨g,t,ht,hxt,hty⟩
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith





end Erdos361.BearingTimeDirection
