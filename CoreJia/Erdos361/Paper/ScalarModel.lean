module
public import Erdos361.W0.CentralFilling

@[expose] public section


/-!
# The window lemma for an abstract completed family (E361_Unified §5)

`Comp X ν`: a Borel additive family `X` on a finite abelian group, avoiding `(1, ν)` and
complementary under reflection about `(1, ν)`.  `Clocked X ν a`: moreover `a ≤ 1/2` is the least
positive time, all times beyond the target are present, and the window of every clock `s ≤ 1/2` is
superadditive up to total time `1 + s`.  Slices, reflection and the centre bound are derived from
these axioms, as in `W0/TimeDirection`, `W0/RootWindows`, `W0/SingleBand`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0MeasuredFibers

namespace Erdos361.Paper.Scalar

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {X : Q → Set ℝ} {ν : Q}

/-- A reflection-complete Borel additive family avoiding `(1, ν)`. -/
structure Comp (X : Q → Set ℝ) (ν : Q) : Prop where
  nonneg : ∀ g t, t ∈ X g → 0 ≤ t
  meas : ∀ g, MeasurableSet (X g)
  origin : (0 : ℝ) ∈ X 0
  add : ∀ g h x y, x ∈ X g → y ∈ X h → x + y ∈ X (g + h)
  avoid : (1 : ℝ) ∉ X ν
  pair : ∀ g t, 0 < t → t < 1 → t ≠ 1 / 2 → (1 - t ∈ X (ν - g) ↔ t ∉ X g)

/-- The least positive time, fullness beyond the target, and the superadditivity of the window of
every clock `s ≤ 1/2`. -/
structure Clocked (X : Q → Set ℝ) (ν : Q) (a : ℝ) : Prop extends Comp X ν where
  pos : 0 < a
  half : a ≤ 1 / 2
  root : ∃ σ, a ∈ X σ
  least : ∀ g t, t ∈ X g → 0 < t → a ≤ t
  full : ∀ g t, 1 < t → t ∈ X g
  window : ∀ s σ, s ∈ X σ → 0 < s → s ≤ 1 / 2 → ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 + s →
    (prefixMass X x - prefixMass X (x - s)) + (prefixMass X y - prefixMass X (y - s)) ≤
      prefixMass X (x + y) - prefixMass X (x + y - s)

omit [AddCommGroup Q] in
theorem mass_nonpos (X : Q → Set ℝ) {t : ℝ} (ht : t ≤ 0) : prefixMass X t = 0 := by
  simp [prefixMass, intervalMass_nonpos _ ht]

namespace Comp
variable (hX : Comp X ν)
include hX

theorem integrable (a b : ℝ) : IntervalIntegrable (density X) volume a b :=
  density_integrable hX.meas a b

theorem mass_eq (t : ℝ) : prefixMass X t = ∫ x in 0..t, density X x := by
  rcases le_total 0 t with ht | ht
  · exact (integral_eq_prefix hX.meas ht).symm
  rw [mass_nonpos X ht]
  have hh : (∫ x in 0..t, density X x) = ∫ _x in 0..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx hi
    rw [uIoc_of_ge ht] at hi
    exact density_zero fun q hq => hx (le_antisymm hi.2 (hX.nonneg q x hq))
  simpa using hh.symm

theorem slice (x y : ℝ) : prefixMass X y - prefixMass X x = ∫ t in x..y, density X t := by
  have h := intervalIntegral.integral_add_adjacent_intervals (hX.integrable 0 x) (hX.integrable x y)
  rw [hX.mass_eq, hX.mass_eq]
  linarith

theorem continuous : Continuous (prefixMass X) := by
  have he : prefixMass X = fun t => ∫ x in 0..t, density X x := funext hX.mass_eq
  rw [he]
  exact intervalIntegral.continuous_primitive hX.integrable 0

omit [Fintype Q] in
theorem multiple_mem {g : Q} {t : ℝ} (ht : t ∈ X g) (n : ℕ) : (n : ℝ) * t ∈ X (n • g) := by
  induction n with
  | zero => simpa using hX.origin
  | succ n ih => simpa [add_mul, succ_nsmul] using hX.add _ _ _ _ ih ht

/-! ### Reflection -/

theorem density_pair {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hh : t ≠ 1 / 2) :
    density X t + density X (1 - t) = 1 := by
  classical
  have hr (g : Q) : occupancy X g t + occupancy X (ν - g) (1 - t) = 1 := by
    have := hX.pair g t h0 h1 hh
    by_cases hg : t ∈ X g
    · simp [occupancy, hg, (not_congr this).2 (not_not.2 hg)]
    · simp [occupancy, hg, this.2 hg]
  have hs := Finset.sum_congr rfl fun g (_ : g ∈ (Finset.univ : Finset Q)) => hr g
  have he := Equiv.sum_comp (Equiv.subLeft ν) (fun g => occupancy X g (1 - t))
  simp only [Equiv.subLeft_apply] at he
  rw [Finset.sum_add_distrib, he] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
  unfold density
  rw [← add_div, hs, div_self (card_pos' (Q := Q)).ne']

private theorem integral_pair {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    (∫ t in 0..d, density X t) + (∫ t in (1 - d)..1, density X t) = d := by
  have hr : IntervalIntegrable (fun t => density X (1 - t)) volume 0 d := by
    simpa using (hX.integrable 1 (1 - d)).comp_sub_left 1
  have hc : (∫ t in 0..d, density X t + density X (1 - t)) = ∫ _t in 0..d, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1 : ℝ), volume.ae_ne (1 / 2 : ℝ)] with t h1' hh ht
    rw [uIoc_of_le h0] at ht
    exact hX.density_pair ht.1 (lt_of_le_of_ne (ht.2.trans h1) h1') hh
  rw [intervalIntegral.integral_add (hX.integrable 0 d) hr,
    intervalIntegral.integral_comp_sub_left, sub_zero] at hc
  simpa using hc

theorem mass_one : prefixMass X 1 = 1 / 2 := by
  have h := hX.integral_pair zero_le_one le_rfl
  rw [sub_self] at h
  rw [hX.mass_eq]
  linarith

theorem reflection {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    prefixMass X (1 - t) - prefixMass X t = 1 / 2 - t := by
  have hp := hX.integral_pair h0 h1
  have h := hX.mass_one
  rw [← hX.slice, ← hX.slice, mass_nonpos X le_rfl] at hp
  linarith

theorem mass_le_half {t : ℝ} (ht : t ≤ 1) : prefixMass X t ≤ 1 / 2 :=
  (prefixMass_mono _ ht).trans_eq hX.mass_one

/-! ### Slices -/

theorem density_anchor {s : ℝ} {σ : Q} (hs : s ∈ X σ) (t : ℝ) : density X t ≤ density X (t + s) := by
  classical
  have hrow (g : Q) : occupancy X g t ≤ occupancy X (g + σ) (t + s) := by
    by_cases hm : t ∈ X g
    · simp [occupancy, hm, hX.add _ _ _ _ hm hs]
    · simpa [occupancy, hm] using indicator_nonneg (s := X (g + σ)) (fun _ _ => zero_le_one) (t + s)
  have hp := Equiv.sum_comp (Equiv.addRight σ) (fun g => occupancy X g (t + s))
  simp only [Equiv.coe_addRight] at hp
  unfold density
  apply div_le_div_of_nonneg_right _ (card_pos' (Q := Q)).le
  rw [← hp]
  exact Finset.sum_le_sum fun g _ => hrow g

theorem slice_anchor {s : ℝ} {σ : Q} (hs : s ∈ X σ) {x y : ℝ} (hxy : x ≤ y) :
    prefixMass X y - prefixMass X x ≤ prefixMass X (y + s) - prefixMass X (x + s) := by
  rw [hX.slice, hX.slice, ← intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_mono hxy (hX.integrable x y)
    (by simpa using (hX.integrable (x + s) (y + s)).comp_add_right s)
    fun t => hX.density_anchor hs t

theorem slice_empty {x y : ℝ} (hxy : x ≤ y) (he : ∀ g t, t ∈ Ioo x y → t ∉ X g) :
    prefixMass X y - prefixMass X x = 0 := by
  rw [hX.slice]
  have h : (∫ t in x..y, density X t) = ∫ _t in x..y, (0 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le hxy fun t ht => density_zero fun g => he g t ht
  simpa using h

private theorem approximate_last {x y ε : ℝ} (hε : 0 < ε)
    (hne : ∃ g t, t ∈ X g ∧ x ≤ t ∧ t ≤ y) :
    ∃ g a, a ∈ X g ∧ x ≤ a ∧ a ≤ y ∧ prefixMass X y ≤ prefixMass X a + ε := by
  let S : Set ℝ := {t | x ≤ t ∧ t ≤ y ∧ ∃ g, t ∈ X g}
  have hS : S.Nonempty := by
    obtain ⟨g, t, ht, hx, hy⟩ := hne
    exact ⟨t, hx, hy, g, ht⟩
  have hbd : BddAbove S := ⟨y, fun _ ht => ht.2.1⟩
  have hx : x ≤ sSup S := by
    obtain ⟨t, ht⟩ := hS
    exact ht.1.trans (le_csSup hbd ht)
  have hy : sSup S ≤ y := csSup_le hS fun _ ht => ht.2.1
  have hgap := hX.slice_empty hy (by
    intro g t ht hm
    have hi : t ∈ S := ⟨hx.trans ht.1.le, ht.2.le, g, hm⟩
    exact (not_le_of_gt ht.1) (le_csSup hbd hi))
  obtain ⟨a, ha, hclose⟩ := exists_lt_of_lt_csSup hS (show sSup S - ε < sSup S by linarith)
  obtain ⟨g, hg⟩ := ha.2.2
  refine ⟨g, a, hg, ha.1, ha.2.1, ?_⟩
  have hl := prefixMass_lipschitz X (le_csSup hbd ha)
  linarith

private theorem approximate_first {x y ε : ℝ} (hε : 0 < ε)
    (hne : ∃ g t, t ∈ X g ∧ x ≤ t ∧ t ≤ y) :
    ∃ g a, a ∈ X g ∧ x ≤ a ∧ a ≤ y ∧ prefixMass X a ≤ prefixMass X x + ε := by
  let S : Set ℝ := {t | x ≤ t ∧ t ≤ y ∧ ∃ g, t ∈ X g}
  have hS : S.Nonempty := by
    obtain ⟨g, t, ht, hx, hy⟩ := hne
    exact ⟨t, hx, hy, g, ht⟩
  have hbd : BddBelow S := ⟨x, fun _ ht => ht.1⟩
  have hx : x ≤ sInf S := le_csInf hS fun _ ht => ht.1
  have hy : sInf S ≤ y := by
    obtain ⟨t, ht⟩ := hS
    exact (csInf_le hbd ht).trans ht.2.1
  have hgap := hX.slice_empty hx (by
    intro g t ht hm
    have hi : t ∈ S := ⟨ht.1.le, ht.2.le.trans hy, g, hm⟩
    exact (not_le_of_gt ht.2) (csInf_le hbd hi))
  obtain ⟨a, ha, hclose⟩ := exists_lt_of_csInf_lt hS (show sInf S < sInf S + ε by linarith)
  obtain ⟨g, hg⟩ := ha.2.2
  refine ⟨g, a, hg, ha.1, ha.2.1, ?_⟩
  have hl := prefixMass_lipschitz X (csInf_le hbd ha)
  linarith

theorem slice_sum {x y u v : ℝ} (hA : ∃ g t, t ∈ X g ∧ x ≤ t ∧ t ≤ y)
    (hB : ∃ g t, t ∈ X g ∧ u ≤ t ∧ t ≤ v) :
    (prefixMass X y - prefixMass X x) + (prefixMass X v - prefixMass X u) ≤
      prefixMass X (y + v) - prefixMass X (x + u) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, a, ha, hxa, hay, hma⟩ := hX.approximate_last (half_pos hε) hA
  obtain ⟨h, b, hb, hub, hbv, hmb⟩ := hX.approximate_first (half_pos hε) hB
  have htA := hX.slice_anchor hb hxa
  have htB := hX.slice_anchor ha hbv
  have hlo := prefixMass_mono X (show x + u ≤ x + b by linarith)
  have hhi := prefixMass_mono X (show v + a ≤ y + v by linarith)
  rw [add_comm b a] at htB
  linarith

theorem slice_iterated {x y : ℝ} (hA : ∃ g t, t ∈ X g ∧ x ≤ t ∧ t ≤ y) (n : ℕ) :
    n * (prefixMass X y - prefixMass X x) ≤ prefixMass X (n * y) - prefixMass X (n * x) := by
  obtain ⟨g, t, ht, hxt, hty⟩ := hA
  induction n with
  | zero => simp
  | succ n ih =>
    have hB : ∃ h u, u ∈ X h ∧ n * x ≤ u ∧ u ≤ n * y :=
      ⟨n • g, n * t, hX.multiple_mem ht n, mul_le_mul_of_nonneg_left hxt (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_left hty (Nat.cast_nonneg n)⟩
    have hh := hX.slice_sum hB ⟨g, t, ht, hxt, hty⟩
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

theorem positive_slice_nonempty {x y : ℝ} (hxy : x ≤ y) (hpos : prefixMass X x < prefixMass X y) :
    ∃ g t, t ∈ X g ∧ x ≤ t ∧ t ≤ y := by
  by_contra he
  have hz := hX.slice_empty hxy fun g t ht hm => he ⟨g, t, hm, ht.1.le, ht.2.le⟩
  linarith

/-! ### The centre bound -/

private def shifted (X : Q → Set ℝ) (c : ℝ) (q : Q) : Set ℝ := {t | t + c ∈ X q}

omit [Fintype Q] in
private theorem shifted_sums_mem (c : ℝ) (n : ℕ) {p : ℝ × Q}
    (hp : p ∈ W0CentralFilling.sums (shifted X c) n) : p.1 + n * c ∈ X p.2 := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := hp
    subst p
    simpa using hX.origin
  | succ n ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hp
    have hh := hX.add _ _ _ _ hu (ih hv)
    convert hh using 1
    simp only [Prod.fst_add, Nat.cast_add, Nat.cast_one]
    ring

/-- The centre bound of §5, centre `c = (1 - t)/n` for a time `t` of the family. -/
theorem center_bound {n : ℕ} (hn : 2 ≤ n) {t c b d : ℝ} {g : Q} (ht : t ∈ X g)
    (hc : (n : ℝ) * c + t = 1) (hbd : b ≤ d) :
    prefixMass X d - prefixMass X b ≤ max (c - b) (d - c) := by
  have r1 := le_max_left (c - b) (d - c)
  have r2 := le_max_right (c - b) (d - c)
  set R := max (c - b) (d - c)
  have hR : 0 ≤ R := by linarith
  have hd (t : ℝ) : density (shifted X c) t = density X (t + c) := rfl
  have he : (∫ x in -R..R, density (shifted X c) x) =
      prefixMass X (c + R) - prefixMass X (c - R) := by
    simp_rw [hd]
    rw [intervalIntegral.integral_comp_add_right, ← hX.slice]
    congr 2 <;> ring
  have hmass : prefixMass X (c + R) - prefixMass X (c - R) ≤ R := by
    by_contra hh
    have hm : ∀ q, MeasurableSet (shifted X c q) := fun q =>
      (hX.meas q).preimage (measurable_id.add_const c)
    have hp := W0CentralFilling.dense_symmetric_sums hm hR (by rw [he]; exact lt_of_not_ge hh)
      n hn (ν - g)
    have hs := hX.add _ _ _ _ (hX.shifted_sums_mem c n hp) ht
    simp only [zero_add, hc, sub_add_cancel] at hs
    exact hX.avoid hs
  have hl := prefixMass_mono X (show c - R ≤ b by linarith)
  have hr := prefixMass_mono X (show d ≤ c + R by linarith)
  linarith

end Comp

end Erdos361.Paper.Scalar
end
