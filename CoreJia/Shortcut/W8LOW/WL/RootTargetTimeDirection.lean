module

public import Shortcut.W8LOW.WL.RootTargetWindows

@[expose] public section


@[expose] public section


/-! Time-direction sum inequalities for the actual Borel additive completion.
No closedness is imposed on the completion. Supremum/infimum approximation
replaces an assumption that the endpoints of a nonempty slice are attained. -/
noncomputable section
open MeasureTheory Set
namespace Shortcut.W8LOW.WL.CoreJiaRootTimeDirection
open Erdos361.W0Contract Erdos361.W0Foundations
open CoreJiaRootCompletion Erdos361.Final CoreJiaRootReflection CoreJiaRootWindows
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]
variable {Ω : Q → Set ℝ} {ν : Q}

/-- Null endpoints are sufficient: the open interior may have no model point. -/
theorem slice_empty (hΩ : TargetAdmissible Ω ν) {x y : ℝ} (hxy : x≤y)
    (he : ∀ g t, t∈Ioo x y → t∉completed Ω ν g) :
    prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x = 0 := by
  rw [slice_integral hΩ]
  have h : (∫ t in x..y, density Ω ν t) = ∫ _t in x..y, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hxy
    intro t ht
    have hh : ∀ g : Q, occupancy Ω ν g t = 0 := by
      intro g
      simp [occupancy,he g t ht]
    simp [density,hh]
  simpa using h

private theorem approximate_last (hΩ : TargetAdmissible Ω ν) {x y ε : ℝ} (hε : 0<ε)
    (hne : ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y) :
    ∃ g a, a∈completed Ω ν g ∧ x≤a ∧ a≤y ∧
      prefixMass (completed Ω ν) y ≤ prefixMass (completed Ω ν) a + ε := by
  let S : Set ℝ := {t | x≤t ∧ t≤y ∧ ∃ g, t∈completed Ω ν g}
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
  have hl := prefixMass_lipschitz (completed Ω ν) (le_csSup hbd ha)
  linarith

private theorem approximate_first (hΩ : TargetAdmissible Ω ν) {x y ε : ℝ} (hε : 0<ε)
    (hne : ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y) :
    ∃ g a, a∈completed Ω ν g ∧ x≤a ∧ a≤y ∧
      prefixMass (completed Ω ν) a ≤ prefixMass (completed Ω ν) x + ε := by
  let S : Set ℝ := {t | x≤t ∧ t≤y ∧ ∃ g, t∈completed Ω ν g}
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
  have hl := prefixMass_lipschitz (completed Ω ν) (csInf_le hbd ha)
  linarith

/-- The time-direction inequality for two genuinely nonempty slices. The
translation labels are arbitrary; neither has to generate the finite group. -/
theorem slice_sum (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {x y u v : ℝ}
    (hA : ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y)
    (hB : ∃ g t, t∈completed Ω ν g ∧ u≤t ∧ t≤v) :
    (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x) +
      (prefixMass (completed Ω ν) v - prefixMass (completed Ω ν) u) ≤
      prefixMass (completed Ω ν) (y+v) - prefixMass (completed Ω ν) (x+u) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,a,ha,hxa,hay,hma⟩ := approximate_last hΩ (half_pos hε) hA
  obtain ⟨h,b,hb,hub,hbv,hmb⟩ := approximate_first hΩ (half_pos hε) hB
  have htA := slice_completed_anchor hΩ hz hb hxa
  have htB := slice_completed_anchor hΩ hz ha hbv
  have hlo := prefixMass_mono (completed Ω ν) (show x+u≤x+b by linarith)
  have hhi := prefixMass_mono (completed Ω ν) (show v+a≤y+v by linarith)
  have hab : b+a=a+b := add_comm _ _
  rw [hab] at htB
  linarith

/-- The old `anchored_sum` row with arbitrary nonnegative integer root counts. -/
theorem anchored_sum (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (r s : ℕ) {x y : ℝ} (hx : r*a≤x) (hy : s*a≤y) :
    (prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (r*a)) +
      (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (s*a)) ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) ((r+s)*a) := by
  have hh := slice_sum hΩ hz
    (show ∃ g t, t∈completed Ω ν g ∧ r*a≤t ∧ t≤x from
      ⟨r • σ,r*a,completed_contains hΩ _ (multiple_mem hΩ ha r),le_rfl,hx⟩)
    (show ∃ g t, t∈completed Ω ν g ∧ s*a≤t ∧ t≤y from
      ⟨s • σ,s*a,completed_contains hΩ _ (multiple_mem hΩ ha s),le_rfl,hy⟩)
  simpa only [Nat.cast_add,add_mul] using hh

/-- `prefix_sum` is derived from actual roots and the vanishing at the minimum. -/
theorem prefix_sum (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t, t∈Ω g → 0<t → a≤t)
    {x y : ℝ} (hx : a≤x) (hy : a≤y) :
    prefixMass (completed Ω ν) x + prefixMass (completed Ω ν) y ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) (2*a) := by
  have hh := anchored_sum hΩ hz ha 1 1 (x := x) (y := y) (by simpa using hx) (by simpa using hy)
  norm_num [mass_at_minimum hΩ ha2 hmin] at hh ⊢
  exact hh

theorem completed_multiple_mem (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {t : ℝ} {g : Q}
    (ht : t∈completed Ω ν g) (n : ℕ) : n*t∈completed Ω ν (n • g) := by
  induction n with
  | zero => simpa using completed_origin hΩ
  | succ n ih =>
    have h := completed_additive hΩ hz ih ht
    simpa [Nat.cast_add,Nat.cast_one,add_mul,add_nsmul] using h

/-- Iterated Minkowski sums, proved by iteration of the two-slice inequality.
There is no assumption that multiplication by n is injective on Q. -/
theorem slice_iterated (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {x y : ℝ}
    (hA : ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y) (n : ℕ) :
    n * (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x) ≤
      prefixMass (completed Ω ν) (n*y) - prefixMass (completed Ω ν) (n*x) := by
  obtain ⟨g,t,ht,hxt,hty⟩ := hA
  induction n with
  | zero => simp
  | succ n ih =>
    have hB : ∃ h u, u∈completed Ω ν h ∧ n*x≤u ∧ u≤n*y :=
      ⟨n • g,n*t,completed_multiple_mem hΩ hz ht n,
        mul_le_mul_of_nonneg_left hxt (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hty (Nat.cast_nonneg n)⟩
    have hh := slice_sum hΩ hz hB ⟨g,t,ht,hxt,hty⟩
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

/-- The `prefix_iterated` row, now for the actual completed model. -/
theorem prefix_iterated (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t, t∈Ω g → 0<t → a≤t)
    {x : ℝ} (hx : a≤x) (n : ℕ) :
    n * prefixMass (completed Ω ν) x ≤
      prefixMass (completed Ω ν) (n*x) - prefixMass (completed Ω ν) (n*a) := by
  have hh := slice_iterated hΩ hz
    (show ∃ g t, t∈completed Ω ν g ∧ a≤t ∧ t≤x from
      ⟨σ,a,completed_contains hΩ _ ha,le_rfl,hx⟩) n
  simpa only [mass_at_minimum hΩ ha2 hmin,sub_zero] using hh

/-- The `dilate_slice` row, including the empty-slice case. Multiplication of
labels is used only for membership witnesses, never to assert measure invariance. -/
theorem dilate_slice (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) {x y : ℝ} (hxy : x≤y) (n shift : ℕ) :
    n * (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x) ≤
      prefixMass (completed Ω ν) (n*y+shift*a) -
        prefixMass (completed Ω ν) (n*x+shift*a) := by
  by_cases hA : ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y
  · have hn := slice_iterated hΩ hz hA n
    have ht := slice_anchor hΩ hz (multiple_mem hΩ ha shift)
      (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n))
    exact hn.trans ht
  · have he := slice_empty hΩ hxy (by
      intro g t ht hm
      exact hA ⟨g,t,hm,ht.1.le,ht.2.le⟩)
    rw [he,mul_zero]
    apply sub_nonneg.mpr
    apply prefixMass_mono
    have hn := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n)
    linarith

theorem positive_slice_nonempty (hΩ : TargetAdmissible Ω ν) {x y : ℝ} (hxy : x≤y)
    (hpos : prefixMass (completed Ω ν) x < prefixMass (completed Ω ν) y) :
    ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y := by
  by_contra he
  have hz := slice_empty hΩ hxy (by
    intro g t ht hm
    exact he ⟨g,t,hm,ht.1.le,ht.2.le⟩)
  linarith

/-- The new positive-satellite rule. Strict positivity is used to supply an
actual point of the satellite; it is not assumed for a measure-zero source. -/
theorem satellite_sum (hΩ : TargetAdmissible Ω ν)
    (hz : ∀ g : Q, (0:ℝ)∈Ω g → g=0) {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) {x y z : ℝ} (hxy : x≤y)
    (hpos : prefixMass (completed Ω ν) x < prefixMass (completed Ω ν) y)
    (r n : ℕ) (hzr : r*a≤z) :
    (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x) +
      n * (prefixMass (completed Ω ν) z - prefixMass (completed Ω ν) (r*a)) ≤
      prefixMass (completed Ω ν) (y+n*z) - prefixMass (completed Ω ν) (x+n*(r*a)) := by
  have hroot : r*a∈completed Ω ν (r • σ) :=
    completed_contains hΩ _ (multiple_mem hΩ ha r)
  have hR : ∃ g t, t∈completed Ω ν g ∧ r*a≤t ∧ t≤z :=
    ⟨r • σ,r*a,hroot,le_rfl,hzr⟩
  have hn := slice_iterated hΩ hz hR n
  have hB : ∃ g t, t∈completed Ω ν g ∧ n*(r*a)≤t ∧ t≤n*z :=
    ⟨n • (r • σ),n*(r*a),completed_multiple_mem hΩ hz hroot n,
      le_rfl,mul_le_mul_of_nonneg_left hzr (Nat.cast_nonneg n)⟩
  have hs := slice_sum hΩ hz (positive_slice_nonempty hΩ hxy hpos) hB
  linarith

end Shortcut.W8LOW.WL.CoreJiaRootTimeDirection

