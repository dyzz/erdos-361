module
public import EarlyTargetWindow
public import Erdos361Final.BetaReturnWindowSum
public import W0Lean.CertificateProfile

@[expose] public section


/-! The time-direction argument of W0Lean.TimeDirection applied to the actual
target completion. Here that completion is additive at every zero-time label. -/
set_option autoImplicit false

noncomputable section
open MeasureTheory Set
namespace Erdos361.Final.EarlyTargetProfile
open Erdos361.W0Contract Erdos361.W0Foundations
open ReturnCompletion ReturnReflection ReturnWindows

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}

/-- Null endpoints are sufficient: the open interior may have no model point. -/
theorem slice_empty (hΩ : ZeroFibre.TargetAdmissible Ω ν) {x y : ℝ} (hxy : x≤y)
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

private theorem approximate_last (hΩ : ZeroFibre.TargetAdmissible Ω ν) {x y ε : ℝ} (hε : 0<ε)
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

private theorem approximate_first (hΩ : ZeroFibre.TargetAdmissible Ω ν) {x y ε : ℝ} (hε : 0<ε)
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
theorem slice_sum (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {x y u v : ℝ}
    (hA : ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y)
    (hB : ∃ g t, t∈completed Ω ν g ∧ u≤t ∧ t≤v) :
    (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x) +
      (prefixMass (completed Ω ν) v - prefixMass (completed Ω ν) u) ≤
      prefixMass (completed Ω ν) (y+v) - prefixMass (completed Ω ν) (x+u) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,a,ha,hxa,hay,hma⟩ := approximate_last hΩ (half_pos hε) hA
  obtain ⟨h,b,hb,hub,hbv,hmb⟩ := approximate_first hΩ (half_pos hε) hB
  have htA := slice_completed_anchor hΩ hb hxa
  have htB := slice_completed_anchor hΩ ha hbv
  have hlo := prefixMass_mono (completed Ω ν) (show x+u≤x+b by linarith)
  have hhi := prefixMass_mono (completed Ω ν) (show v+a≤y+v by linarith)
  have hab : b+a=a+b := add_comm _ _
  rw [hab] at htB
  linarith

/-- The old `anchored_sum` row with arbitrary nonnegative integer root counts. -/
theorem anchored_sum (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (r s : ℕ) {x y : ℝ} (hx : r*a≤x) (hy : s*a≤y) :
    (prefixMass (completed Ω ν) x - prefixMass (completed Ω ν) (r*a)) +
      (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) (s*a)) ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) ((r+s)*a) := by
  have hh := slice_sum hΩ
    (show ∃ g t, t∈completed Ω ν g ∧ r*a≤t ∧ t≤x from
      ⟨r • σ,r*a,completed_contains hΩ _ (multiple_mem hΩ ha r),le_rfl,hx⟩)
    (show ∃ g t, t∈completed Ω ν g ∧ s*a≤t ∧ t≤y from
      ⟨s • σ,s*a,completed_contains hΩ _ (multiple_mem hΩ ha s),le_rfl,hy⟩)
  simpa only [Nat.cast_add,add_mul] using hh

/-- `prefix_sum` is derived from actual roots and the vanishing at the minimum. -/
theorem prefix_sum (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t, t∈Ω g → 0<t → a≤t)
    {x y : ℝ} (hx : a≤x) (hy : a≤y) :
    prefixMass (completed Ω ν) x + prefixMass (completed Ω ν) y ≤
      prefixMass (completed Ω ν) (x+y) - prefixMass (completed Ω ν) (2*a) := by
  have hh := anchored_sum hΩ ha 1 1 (x := x) (y := y) (by simpa using hx) (by simpa using hy)
  norm_num [mass_at_minimum hΩ ha2 hmin] at hh ⊢
  exact hh

theorem completed_multiple_mem (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {t : ℝ} {g : Q}
    (ht : t∈completed Ω ν g) (n : ℕ) : n*t∈completed Ω ν (n • g) := by
  induction n with
  | zero => simpa using completed_origin hΩ
  | succ n ih =>
    have h := completed_additive hΩ ih ht
    simpa [Nat.cast_add,Nat.cast_one,add_mul,add_nsmul] using h

/-- Iterated Minkowski sums, proved by iteration of the two-slice inequality.
There is no assumption that multiplication by n is injective on Q. -/
theorem slice_iterated (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {x y : ℝ}
    (hA : ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y) (n : ℕ) :
    n * (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x) ≤
      prefixMass (completed Ω ν) (n*y) - prefixMass (completed Ω ν) (n*x) := by
  obtain ⟨g,t,ht,hxt,hty⟩ := hA
  induction n with
  | zero => simp
  | succ n ih =>
    have hB : ∃ h u, u∈completed Ω ν h ∧ n*x≤u ∧ u≤n*y :=
      ⟨n • g,n*t,completed_multiple_mem hΩ ht n,
        mul_le_mul_of_nonneg_left hxt (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hty (Nat.cast_nonneg n)⟩
    have hh := slice_sum hΩ hB ⟨g,t,ht,hxt,hty⟩
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

/-- The `prefix_iterated` row, now for the actual completed model. -/
theorem prefix_iterated (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) (ha2 : a≤1/2)
    (hmin : ∀ g t, t∈Ω g → 0<t → a≤t)
    {x : ℝ} (hx : a≤x) (n : ℕ) :
    n * prefixMass (completed Ω ν) x ≤
      prefixMass (completed Ω ν) (n*x) - prefixMass (completed Ω ν) (n*a) := by
  have hh := slice_iterated hΩ
    (show ∃ g t, t∈completed Ω ν g ∧ a≤t ∧ t≤x from
      ⟨σ,a,completed_contains hΩ _ ha,le_rfl,hx⟩) n
  simpa only [mass_at_minimum hΩ ha2 hmin,sub_zero] using hh

/-- The `dilate_slice` row, including the empty-slice case. Multiplication of
labels is used only for membership witnesses, never to assert measure invariance. -/
theorem dilate_slice (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a : ℝ} {σ : Q}
    (ha : a∈Ω σ) {x y : ℝ} (hxy : x≤y) (n shift : ℕ) :
    n * (prefixMass (completed Ω ν) y - prefixMass (completed Ω ν) x) ≤
      prefixMass (completed Ω ν) (n*y+shift*a) -
        prefixMass (completed Ω ν) (n*x+shift*a) := by
  by_cases hA : ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y
  · have hn := slice_iterated hΩ hA n
    have ht := slice_anchor hΩ (multiple_mem hΩ ha shift)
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

theorem positive_slice_nonempty (hΩ : ZeroFibre.TargetAdmissible Ω ν) {x y : ℝ} (hxy : x≤y)
    (hpos : prefixMass (completed Ω ν) x < prefixMass (completed Ω ν) y) :
    ∃ g t, t∈completed Ω ν g ∧ x≤t ∧ t≤y := by
  by_contra he
  have hz := slice_empty hΩ hxy (by
    intro g t ht hm
    exact he ⟨g,t,hm,ht.1.le,ht.2.le⟩)
  linarith

/-- The new positive-satellite rule. Strict positivity is used to supply an
actual point of the satellite; it is not assumed for a measure-zero source. -/
theorem satellite_sum (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a : ℝ} {σ : Q}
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
  have hn := slice_iterated hΩ hR n
  have hB : ∃ g t, t∈completed Ω ν g ∧ n*(r*a)≤t ∧ t≤n*z :=
    ⟨n • (r • σ),n*(r*a),completed_multiple_mem hΩ hroot n,
      le_rfl,mul_le_mul_of_nonneg_left hzr (Nat.cast_nonneg n)⟩
  have hs := slice_sum hΩ (positive_slice_nonempty hΩ hxy hpos) hB
  linarith


/-- The completed CDF rows whose validity is independent of any target
clock. A certificate can combine these with its own licensed windows. -/
structure PhysicalProfile (a : ℝ) (G : ℝ → ℝ) : Prop where
  a_pos : 0 < a
  a_half : a ≤ 1/2
  nonneg : ∀ t, 0 ≤ G t
  upper : ∀ t, t ≤ 1 → G t ≤ 1/2
  nonpos : ∀ t, t ≤ 0 → G t = 0
  minimum : G a = 0
  mono : ∀ x y, x ≤ y → G x-G y ≤ 0
  lip : ∀ x y, x ≤ y → G y-G x ≤ y-x
  reflection : ∀ t, 0 ≤ t → t ≤ 1 → G (1-t)-G t = 1/2-t
  window_mono : ∀ (n : ℕ) x y, x ≤ y → G x-G (x-n*a)-G y+G (y-n*a) ≤ 0
  prefix_sum : ∀ x y, a ≤ x → a ≤ y → G x+G y-G (x+y)+G (2*a) ≤ 0
  prefix_iterated : ∀ (n : ℕ) x, a ≤ x → n*G x-G (n*x)+G (n*a) ≤ 0
  anchored_sum : ∀ (r s : ℕ) x y, r*a ≤ x → s*a ≤ y →
    G x+G y-G (r*a)-G (s*a)-G (x+y)+G ((r+s)*a) ≤ 0
  dilate_slice : ∀ (n s : ℕ) x y, x ≤ y → n*G y-n*G x-G (n*y+s*a)+G (n*x+s*a) ≤ 0
  satellite_sum : ∀ (r n : ℕ) x y z, x ≤ y → G x < G y → r*a ≤ z →
    G y-G x+n*G z-n*G (r*a)-G (y+n*z)+G (x+n*(r*a)) ≤ 0

theorem physical_of_model (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a : ℝ} {σ : Q} (ha : 0 < a) (ha2 : a ≤ 1/2)
    (hroot : a ∈ Ω σ) (hmin : ∀ g t, t ∈ Ω g → 0 < t → a ≤ t) :
    PhysicalProfile a (prefixMass (completed Ω ν)) := by
  refine ⟨ha, ha2, prefixMass_nonneg _, fun _ h => mass_le_half hΩ h,
    fun _ h => mass_nonpos h, mass_at_minimum hΩ ha2 hmin,
    fun _ _ h => sub_nonpos.mpr (prefixMass_mono _ h), ?_,
    fun _ h h' => mass_reflection hΩ h h', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    linarith only [prefixMass_lipschitz (completed Ω ν) hxy]
  · intro n x y hxy
    linarith only [multiple_window_monotone hΩ hroot n hxy]
  · intro x y hx hy
    linarith only [prefix_sum hΩ hroot ha2 hmin hx hy]
  · intro n x hx
    linarith only [prefix_iterated hΩ hroot ha2 hmin hx n]
  · intro r s x y hx hy
    linarith only [anchored_sum hΩ hroot r s hx hy]
  · intro n s x y hxy
    linarith only [dilate_slice hΩ hroot hxy n s]
  · intro r n x y z hxy hpos hrz
    linarith only [satellite_sum hΩ hroot hxy hpos r n hrz]

theorem of_model_of_windows (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a : ℝ} {σ : Q} (ha : 0 < a) (ha2 : a ≤ 1/2)
    (hroot : a ∈ Ω σ) (hmin : ∀ g t, t ∈ Ω g → 0 < t → a ≤ t)
    (hwindow : let G := prefixMass (completed Ω ν)
      ∀ (n : ℕ), 0 < n → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 →
        (G x-G (x-n*a))+(G y-G (y-n*a)) ≤ G (x+y)-G (x+y-n*a)) :
    Erdos361.W0CertificateProfile.Profile a (prefixMass (completed Ω ν)) := by
  have p := physical_of_model hΩ ha ha2 hroot hmin
  refine ⟨p.a_pos,p.a_half,p.nonneg,p.upper,p.nonpos,p.minimum,p.mono,p.lip,p.reflection,
    ?_,p.window_mono,p.prefix_sum,p.prefix_iterated,p.anchored_sum,p.dilate_slice,p.satellite_sum⟩
  intro n hn x y hx hy hxy
  linarith only [hwindow n hn x y hx hy hxy]

/-- An actual early target point supplies the same missing point for every root. -/
theorem of_model (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a b : ℝ} {σ : Q} (ha : 0 < a) (ha2 : a ≤ 1/2)
    (hroot : a ∈ Ω σ) (hmin : ∀ g t, t ∈ Ω g → 0 < t → a ≤ t)
    (hb : b ∈ Ω ν) (hshort : 3*b ≤ 1+a) :
    Erdos361.W0CertificateProfile.Profile a (prefixMass (completed Ω ν)) := by
  apply of_model_of_windows hΩ ha ha2 hroot hmin
  dsimp only
  intro n hn x y hx hy hxy
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hn1 ha.le
  exact EarlyTargetWindow.window_sum hΩ
    (mul_pos (Nat.cast_pos.mpr hn) ha) (multiple_mem hΩ hroot n)
    hb (by linarith only [hshort, hm]) hx hy hxy

/-- Superadditivity at the actual minimum yields the same profile rows for
integer-width windows by telescoping their translates. -/
theorem of_qualified_minimum (hΩ : ZeroFibre.TargetAdmissible Ω ν)
    {a : ℝ} {σ : Q} (ha : 0 < a) (ha2 : a ≤ 1/2)
    (hroot : a ∈ Ω σ) (hmin : ∀ g t, t ∈ Ω g → 0 < t → a ≤ t)
    (hqual : ν ∈ AddSubgroup.zmultiples σ) :
    Erdos361.W0CertificateProfile.Profile a (prefixMass (completed Ω ν)) := by
  let G := prefixMass (completed Ω ν)
  let W (t : ℝ) := G t - G (t-a)
  have hmono : Monotone W := fun _ _ hxy => window_monotone hΩ hroot hxy
  have hzero {t : ℝ} (ht : t ≤ 0) : W t = 0 := by
    dsimp only [W, G]
    rw [mass_nonpos ht, mass_nonpos (by linarith only [ht, ha] : t-a ≤ 0), sub_zero]
  have hshift {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1) (hs : 0 ≤ s) :
      W (x-s) + W (y-s) ≤ W (x+y-s) := by
    by_cases hxs : 0 ≤ x-s
    · by_cases hys : 0 ≤ y-s
      · exact (ReturnWindowSum.window_sum hΩ ha hroot hqual hxs hys (by linarith only [hxy, hs])).trans
          (hmono (by linarith only [hs] : x-s+(y-s) ≤ x+y-s))
      · rw [hzero (le_of_not_ge hys), add_zero]
        exact hmono (by linarith only [hy] : x-s ≤ x+y-s)
    · rw [hzero (le_of_not_ge hxs), zero_add]
      exact hmono (by linarith only [hx] : y-s ≤ x+y-s)
  apply of_model_of_windows hΩ ha ha2 hroot hmin
  dsimp only
  intro n _ x y hx hy hxy
  change (G x-G (x-n*a))+(G y-G (y-n*a)) ≤ G (x+y)-G (x+y-n*a)
  have hrepeat (k : ℕ) :
      (G x-G (x-k*a))+(G y-G (y-k*a)) ≤ G (x+y)-G (x+y-k*a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hw := hshift hx hy hxy (mul_nonneg (Nat.cast_nonneg k) ha.le)
      simp only [W] at hw
      have hcut (t : ℝ) : t-((k+1 : ℕ) : ℝ)*a = t-k*a-a := by push_cast; ring
      simp only [hcut]
      linarith only [hw, ih]
  exact hrepeat n

end Erdos361.Final.EarlyTargetProfile

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.EarlyTargetProfile.of_model
