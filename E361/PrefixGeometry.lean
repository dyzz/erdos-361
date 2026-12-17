module
public import Erdos361Final.BetaLeastRootShift
public import Erdos361Final.BetaSupport
public import Erdos361Final.BetaReturnWindowSum
public import W0Lean.CentralFilling
public import W0Lean.SingleBand

@[expose] public section


set_option autoImplicit false

open Set MeasureTheory
open scoped Pointwise

namespace Erdos361.Final

open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers
open Erdos361.W0CentralFilling

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}





/-- A closed, finite family of fibres with a positive gap and a positive
point has a global attained positive minimum. -/
theorem least_positive_of_uniform_gap {ε : ℝ}
    (hclosed : ∀ g, IsClosed (Ω g)) (hε : 0 < ε)
    (hgap : ∀ g t, t ∈ Ω g → 0 < t → ε ≤ t)
    (hpositive : ∃ g t, t ∈ Ω g ∧ 0 < t) : ∃ a, LeastRoot.IsLeastPositive Ω a := by
  obtain ⟨g, t, ht, ht0⟩ := hpositive
  let Z := (⋃ g, Ω g) ∩ Ici ε
  have hc : IsClosed Z := (isClosed_iUnion_of_finite hclosed).inter isClosed_Ici
  have hne : Z.Nonempty := ⟨t, mem_iUnion.mpr ⟨g, ht⟩, hgap g t ht ht0⟩
  have hb : BddBelow Z := ⟨ε, fun _ h => h.2⟩
  obtain ⟨ha, hleast⟩ := hc.isLeast_csInf hne hb
  exact ⟨sInf Z, hε.trans_le ha.2, mem_iUnion.mp ha.1,
    fun g s hs hs0 => hleast ⟨mem_iUnion.mpr ⟨g, hs⟩, hgap g s hs hs0⟩⟩

private theorem integral_density_eq_prefix_sub (hm : ∀ g, MeasurableSet (Ω g))
    {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    (∫ t in l..u, density Ω t) = prefixMass Ω u - prefixMass Ω l := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hm 0 l) (density_integrable hm l u)
  rw [integral_eq_prefix hm hl, integral_eq_prefix hm hu] at h
  linarith





/-- The ordinary all-target version of the centered band in claim 396.
It uses original fibers, including null points, throughout. -/
theorem centered_interval_prefix_sub_le (hΩ : TargetAdmissible Ω ν)
    (n : ℕ) (hn : 2 ≤ n) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    prefixMass Ω u - prefixMass Ω l ≤ max (1 / (n : ℝ) - l) (u - 1 / n) := by
  let c : ℝ := 1 / (n : ℝ)
  let r := max (c - l) (u - c)
  have hc : (n : ℝ) * c = 1 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [c]
    field_simp
  have h₁ : c - r ≤ l := by dsimp [r]; linarith [le_max_left (c - l) (u - c)]
  have h₂ : u ≤ c + r := by dsimp [r]; linarith [le_max_right (c - l) (u - c)]
  let B (g : Q) : Set ℝ := {t | t + c ∈ Ω g}
  have hB (g : Q) : MeasurableSet (B g) :=
    (hΩ.closed g).measurableSet.preimage (measurable_id.add_const c)
  have hm (g : Q) : MeasurableSet (Ω g) := (hΩ.closed g).measurableSet
  have hshift (t : ℝ) : density B t = density Ω (t + c) := rfl
  have hsum (k : ℕ) {p : ℝ × Q} (hp : p ∈ sums B k) : p.1 + k * c ∈ Ω p.2 := by
    induction k generalizing p with
    | zero =>
      have he : p = 0 := hp
      subst p
      simpa using hΩ.origin
    | succ k ih =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hp
      have ha := hΩ.additive x.2 y.2 (x.1 + c) (y.1 + k * c) hx (ih hy)
      convert ha using 1
      simp only [Prod.fst_add, Nat.cast_succ]
      ring
  have hpart : (∫ t in l - c..u - c, density B t) = prefixMass Ω u - prefixMass Ω l := by
    simp_rw [hshift]
    rw [intervalIntegral.integral_comp_add_right, sub_add_cancel, sub_add_cancel]
    exact integral_density_eq_prefix_sub hm hl (hl.trans hlu)
  have hincl : (∫ t in l - c..u - c, density B t) ≤ (∫ t in -r..r, density B t) := by
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith) (Filter.Eventually.of_forall (density_nonneg B)) (density_integrable hB (-r) r)
  by_contra! hbad
  have hlarge : r < (∫ t in -r..r, density B t) := by
    change r < prefixMass Ω u - prefixMass Ω l at hbad
    exact hbad.trans_le (hpart ▸ hincl)
  have ht := hsum n (dense_symmetric_sums hB (show 0 ≤ r by linarith) hlarge n hn ν)
  exact hΩ.avoids (by simpa only [Prod.fst, Prod.snd, zero_add, hc] using ht)

/-- One large-minimum exit uniform over all reciprocal cells, with no
restriction on the target or its label group's order. -/
theorem prefixMass_le_envelope_of_large_minimum (hΩ : TargetAdmissible Ω ν)
    {a d : ℝ} (ha : LeastRoot.IsLeastPositive Ω a) (n : ℕ) (hn : 2 ≤ n)
    (hl : 1 / (n : ℝ) ≤ d) (hu : d ≤ 1 / ((n : ℝ) - 1))
    (hmin : 1 / ((n : ℝ) + 1) ≤ a) :
    prefixMass Ω d ≤ envelope d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 ≤ d := (by positivity : 0 ≤ 1 / (n : ℝ)).trans hl
  by_cases h : a ≤ d
  · have hb := centered_interval_prefix_sub_le hΩ n hn ha.1.le h
    rw [LeastRoot.mass_zero_below hΩ ha le_rfl, sub_zero] at hb
    have he : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp; ring
    exact (hb.trans (max_le_max (by linarith) le_rfl)).trans
      (Erdos361.W0SingleBand.single_band_envelope n hn hd hl hu)
  · rw [LeastRoot.mass_zero_below hΩ ha (le_of_not_ge h)]
    exact envelope_nonneg _

/-- The original large-minimum exit at the scored cutoff's reciprocal cell. -/
def HasLargeMinimum (Ω : Q → Set ℝ) (d : ℝ) : Prop :=
  ∃ a, LeastRoot.IsLeastPositive Ω a ∧ 1 / ((⌈1 / d⌉₊ : ℝ) + 1) ≤ a

private theorem reciprocalCell {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2) :
    let n : ℕ := ⌈1 / d⌉₊
    2 ≤ n ∧ 1 / (n : ℝ) ≤ d ∧ d ≤ 1 / ((n : ℝ) - 1) := by
  let n : ℕ := ⌈1 / d⌉₊
  have hnlo : 1 / d ≤ (n : ℝ) := Nat.le_ceil _
  have hnhi : (n : ℝ) < 1 / d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn2 : (2 : ℝ) ≤ n := ((le_div_iff₀ hd).mpr (by linarith)).trans hnlo
  have hn : 2 ≤ n := by exact_mod_cast hn2
  have hlo : 1 / (n : ℝ) ≤ d := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < n)]
    simpa only [mul_comm] using (div_le_iff₀ hd).mp hnlo
  have hhi : d ≤ 1 / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
    have hb : (n : ℝ) - 1 < 1 / d := by linarith
    simpa only [mul_comm] using ((lt_div_iff₀ hd).mp hb).le
  exact ⟨hn, hlo, hhi⟩

theorem prefixMass_le_envelope_of_hasLargeMinimum (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2) (hm : HasLargeMinimum Ω d) :
    prefixMass Ω d ≤ envelope d := by
  obtain ⟨a, ha, hlarge⟩ := hm
  obtain ⟨hn, hlo, hhi⟩ := reciprocalCell hd hdhalf
  exact prefixMass_le_envelope_of_large_minimum hΩ ha _ hn hlo hhi hlarge

/-- Pack windows on one actual qualified clock. Each cutoff is in the
original scored half-window and at least the clock. Lower prefixes are
scored on the same physical object as the upper cutoffs. -/
theorem qualified_clock_pack (hΩ : TargetAdmissible Ω ν)
    {a : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (cuts : List ℝ)
    (hcuts : ∀ t ∈ cuts, a ≤ t ∧ t ≤ 1 / 2) (hbudget : cuts.sum ≤ 1 + a) :
    (cuts.map (fun t => prefixMass Ω t - prefixMass Ω (t - a))).sum ≤ a := by
  let G := prefixMass (ReturnCompletion.completed Ω ν)
  let W (x : ℝ) := G x - G (x - a)
  have hsum (xs : List ℝ) (hxs : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      exact add_nonneg (hxs x (by simp)) (ih (fun y hy => hxs y (by simp [hy])))
  have hsubadd (xs : List ℝ) (hxs : ∀ x ∈ xs, 0 ≤ x) (hb : xs.sum ≤ 1) :
      (xs.map W).sum ≤ W xs.sum := by
    induction xs with
    | nil =>
      change 0 ≤ G 0 - G (0 - a)
      exact sub_nonneg.mpr (prefixMass_mono _ (by linarith))
    | cons x xs ih =>
      have hx := hxs x (by simp)
      have hxs' (y : ℝ) (hy : y ∈ xs) := hxs y (by simp [hy])
      have hbudget' : x + xs.sum ≤ 1 := hb
      have hw := ReturnWindowSum.window_sum hΩ.toZeroFibre ha hz hgen hx (hsum xs hxs') hbudget'
      change W x + W xs.sum ≤ W (x + xs.sum) at hw
      change W x + (xs.map W).sum ≤ W (x + xs.sum)
      linarith only [ih hxs' (by linarith), hw]
  have hmass (x : ℝ) (hx : x ∈ cuts) :
      prefixMass Ω x - prefixMass Ω (x - a) = W x := by
    have h := (hcuts x hx).2
    dsimp [W, G]
    rw [ReturnCompletion.completed_mass hΩ.toZeroFibre h,
      ReturnCompletion.completed_mass hΩ.toZeroFibre (by linarith)]
  rw [List.map_congr_left hmass]
  cases cuts with
  | nil => simpa using ha.le
  | cons t xs =>
    obtain ⟨hat, ht⟩ := hcuts t (by simp)
    have hs : xs.sum ≤ 1 + a - t := by simp only [List.sum_cons] at hbudget; linarith
    have hl := hsubadd xs (fun x hx => ha.le.trans (hcuts x (by simp [hx])).1) (by linarith)
    have hw := ReturnWindows.window_monotone hΩ.toZeroFibre hz hs
    have h₁ := ReturnReflection.mass_reflection hΩ.toZeroFibre (t := t) (ha.le.trans hat) (by linarith)
    have h₂ := ReturnReflection.mass_reflection hΩ.toZeroFibre (t := t - a) (by linarith) (by linarith)
    change W xs.sum ≤ W (1 + a - t) at hw
    change G (1 - t) - G t = _ at h₁
    change G (1 - (t - a)) - G (t - a) = _ at h₂
    have hflip : W (1 + a - t) = a - W t := by
      dsimp [W]
      rw [show 1 + a - t = 1 - (t - a) by ring, show 1 - (t - a) - a = 1 - t by ring]
      linarith
    rw [hflip] at hw
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem qualified_clock_tail (hΩ : TargetAdmissible Ω ν)
    {a t : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (n : ℕ) (hn : 2 ≤ n)
    (hat : a ≤ t) (hthalf : t ≤ 1 / 2) (hbudget : (n : ℝ) * t ≤ 1 + a) :
    prefixMass Ω t - prefixMass Ω (t - a) ≤ a / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := qualified_clock_pack hΩ ha hz hgen (List.replicate n t)
    (fun x hx => (List.eq_of_mem_replicate hx).symm ▸ ⟨hat, hthalf⟩)
    (by simpa [List.sum_replicate, nsmul_eq_mul] using hbudget)
  apply (le_div_iff₀ hn').mpr
  simpa [List.map_replicate, List.sum_replicate, nsmul_eq_mul, mul_comm] using h




theorem qualified_single_band_prefix (hΩ : TargetAdmissible Ω ν)
    {a t : ℝ} {z : Q} (ha : LeastRoot.IsLeastPositive Ω a) (hz : a ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (n : ℕ) (hn : 2 ≤ n)
    (ht : t ≤ 2 * a) (hthalf : t ≤ 1 / 2) (hbudget : (n : ℝ) * t ≤ 1 + a) :
    prefixMass Ω t ≤ a / (n : ℝ) := by
  by_cases hat : a ≤ t
  · have h := qualified_clock_tail hΩ ha.1 hz hgen n hn hat hthalf hbudget
    rwa [LeastRoot.mass_zero_below hΩ ha (show t - a ≤ a by linarith), sub_zero] at h
  · rw [LeastRoot.mass_zero_below hΩ ha (le_of_not_ge hat)]
    exact div_nonneg ha.1.le (Nat.cast_nonneg n)

def HasQualifiedSingleBand (Ω : Q → Set ℝ) (ν : Q) (d : ℝ) : Prop :=
  ∃ a z, LeastRoot.IsLeastPositive Ω a ∧ a ∈ Ω z ∧
    ν ∈ AddSubgroup.zmultiples z ∧ d ≤ 2 * a

/-- The full qualified single-band exit, with the same scalar envelope as
the original candidate. Only this actual generator is used. -/
theorem prefixMass_le_envelope_of_qualifiedSingleBand (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2) (hm : HasQualifiedSingleBand Ω ν d) :
    prefixMass Ω d ≤ envelope d := by
  obtain ⟨a, z, ha, hz, hgen, hband⟩ := hm
  let n : ℕ := ⌈1 / d⌉₊
  obtain ⟨hn, hlo, hhi⟩ := reciprocalCell hd hdhalf
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases hlarge : 1 / ((n : ℝ) + 1) ≤ a
  · exact prefixMass_le_envelope_of_large_minimum hΩ ha n hn hlo hhi hlarge
  let t := min d ((1 + a) / (n : ℝ))
  have htd : t ≤ d := min_le_left _ _
  have hb : (n : ℝ) * t ≤ 1 + a := by
    have h := (le_div_iff₀ hn').mp (min_le_right d ((1 + a) / (n : ℝ)))
    simpa only [mul_comm] using h
  have hp := qualified_single_band_prefix hΩ ha hz hgen n hn (htd.trans hband)
    (htd.trans hdhalf) hb
  have htarget := Erdos361.W0SingleBand.single_band_envelope n hn hd.le hlo hhi
  rcases le_total d ((1 + a) / (n : ℝ)) with h | h
  · dsimp [t] at hp
    rw [min_eq_left h] at hp
    have hbound : a / (n : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      have hl := div_le_div_of_nonneg_right (le_of_not_ge hlarge) hn'.le
      simpa only [div_div, mul_comm] using hl
    exact hp.trans (hbound.trans ((le_max_left _ _).trans htarget))
  · have hl := prefixMass_lipschitz Ω h
    dsimp [t] at hp
    rw [min_eq_right h] at hp
    have he : a / (n : ℝ) + (d - (1 + a) / (n : ℝ)) = d - 1 / (n : ℝ) := by
      field_simp; ring
    exact (hl.trans (by linarith)).trans ((le_max_right _ _).trans htarget)

theorem prefixMass_le_envelope_of_minimum_exit (hΩ : TargetAdmissible Ω ν)
    {d : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2)
    (h : HasLargeMinimum Ω d ∨ HasQualifiedSingleBand Ω ν d) :
    prefixMass Ω d ≤ envelope d :=
  h.elim (prefixMass_le_envelope_of_hasLargeMinimum hΩ hd hdhalf)
    (prefixMass_le_envelope_of_qualifiedSingleBand hΩ hd hdhalf)

end Erdos361.Final

#print axioms Erdos361.Final.centered_interval_prefix_sub_le
#print axioms Erdos361.Final.prefixMass_le_envelope_of_large_minimum
#print axioms Erdos361.Final.prefixMass_le_envelope_of_hasLargeMinimum
#print axioms Erdos361.Final.qualified_clock_pack
#print axioms Erdos361.Final.qualified_clock_tail
#print axioms Erdos361.Final.qualified_single_band_prefix
#print axioms Erdos361.Final.prefixMass_le_envelope_of_qualifiedSingleBand
