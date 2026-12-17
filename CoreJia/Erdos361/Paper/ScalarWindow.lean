module
public import Erdos361.W0.CircleProjection
public import Erdos361.W0.PeriodKneser
public import Erdos361.W0.Foundations

@[expose] public section


/-!
# Windows of a source and its safe part (E361_Unified §6, formula (J))

`WPair A B`: `A ⊆ [0,∞)` is a Borel additive monoid, `B ⊆ A` is an ideal of `A` with `1 ∉ B`.
With `wnd S s t` the length of `S` in `(t - s, t]` and `s ∈ A`, `s > 0`, we prove
`wnd B s u + wnd A s x ≤ wnd B s (u + x)` for `inf B ≤ u`, `0 ≤ x`, `u + x ≤ 1 + s`
(Kneser's theorem on the circle of length `s`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0CircleProjection

namespace Erdos361.Paper.Scalar

/-- A Borel additive monoid `A` and an ideal `B ⊆ A` avoiding `1`. -/
structure WPair (A B : Set ℝ) : Prop where
  measA : MeasurableSet A
  measB : MeasurableSet B
  nonneg : ∀ t ∈ A, 0 ≤ t
  sub : B ⊆ A
  zero : (0 : ℝ) ∈ A
  addA : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A
  addB : ∀ x ∈ B, ∀ y ∈ A, x + y ∈ B
  avoid : (1 : ℝ) ∉ B

/-- The mass of `S` in the window `(t - s, t]`. -/
def wnd (S : Set ℝ) (s t : ℝ) : ℝ := intervalMass S t - intervalMass S (t - s)

theorem wnd_eq {S : Set ℝ} (hS : MeasurableSet S) (h0 : ∀ t ∈ S, 0 ≤ t) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : wnd S s t = (volume (S ∩ Ioc (t - s) t)).toReal := by
  have e (r : ℝ) : S ∩ Icc 0 r = S ∩ Iic r := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0 x h.1, h.2⟩⟩
  have hu : S ∩ Icc 0 t = (S ∩ Icc 0 (t - s)) ∪ (S ∩ Ioc (t - s) t) := by
    rw [e, e, ← inter_union_distrib_left, Iic_union_Ioc_eq_Iic (by linarith)]
  have hd : Disjoint (S ∩ Icc 0 (t - s)) (S ∩ Ioc (t - s) t) := by
    rw [disjoint_left]
    exact fun x h1 h2 => (not_lt_of_ge h1.2.2) h2.2.1
  have hf : volume (S ∩ Ioc (t - s) t) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (by simp)
  unfold wnd intervalMass
  rw [hu, measure_union hd (hS.inter measurableSet_Ioc),
    ENNReal.toReal_add (intervalMass_lt_top S _).ne hf.ne]
  ring

theorem wnd_nonneg (S : Set ℝ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 0 ≤ wnd S s t :=
  sub_nonneg.2 (intervalMass_mono S (by linarith))

theorem wnd_le (S : Set ℝ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : wnd S s t ≤ s := by
  have := intervalMass_lipschitz S (d₁ := t - s) (d₂ := t) (by linarith)
  unfold wnd
  linarith

theorem wnd_up (S : Set ℝ) (s : ℝ) {t t' : ℝ} (h : t ≤ t') : wnd S s t' ≤ wnd S s t + (t' - t) := by
  have := intervalMass_lipschitz S h
  have := intervalMass_mono S (show t - s ≤ t' - s by linarith)
  unfold wnd
  linarith

theorem wnd_down (S : Set ℝ) (s : ℝ) {t t' : ℝ} (h : t ≤ t') : wnd S s t ≤ wnd S s t' + (t' - t) := by
  have := intervalMass_lipschitz S (show t - s ≤ t' - s by linarith)
  have := intervalMass_mono S h
  unfold wnd
  linarith

theorem wnd_le_self (S : Set ℝ) (s : ℝ) {t : ℝ} (h : 0 ≤ t) : wnd S s t ≤ t := by
  have := intervalMass_le_self S h
  have := intervalMass_nonneg S (t - s)
  unfold wnd
  linarith

theorem wnd_continuous (S : Set ℝ) (s : ℝ) : Continuous (wnd S s) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x), abs_le]
    constructor <;> linarith [wnd_up S s h, wnd_down S s h]
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y), abs_le]
    constructor <;> linarith [wnd_up S s h, wnd_down S s h]

namespace WPair
variable {A B : Set ℝ} (h : WPair A B) {s : ℝ}
include h

theorem mult {c : ℝ} (hs : s ∈ A) (n : ℕ) (hc : c ∈ A) : c + n * s ∈ A := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have := h.addA _ ih _ hs
    convert this using 1; push_cast; ring

theorem multB {c : ℝ} (hs : s ∈ A) (n : ℕ) (hc : c ∈ B) : c + n * s ∈ B :=
  h.addB c hc _ (by simpa using h.mult hs n h.zero)

omit h in
private theorem shift_in (hs0 : 0 < s) {c t : ℝ} (hc : c ≤ t) :
    ∃ n : ℕ, c + n * s ∈ Ioc (t - s) t := by
  refine ⟨⌊(t - c) / s⌋₊, ?_, ?_⟩
  · have := (div_lt_iff₀ hs0).1 (Nat.lt_floor_add_one ((t - c) / s))
    linarith
  · have := (le_div_iff₀ hs0).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 hc) hs0.le))
    linarith

private theorem window_strict (hs0 : 0 < s) (hs : s ∈ A) {u x : ℝ} (hu : ∃ b ∈ B, b ≤ u)
    (hx : 0 ≤ x) (hux : u + x < 1 + s) : wnd B s u + wnd A s x ≤ wnd B s (u + x) := by
  have : Fact (0 < s) := ⟨hs0⟩
  have h0B : ∀ t ∈ B, 0 ≤ t := fun t ht => h.nonneg t (h.sub ht)
  obtain ⟨b, hb, hbu⟩ := hu
  obtain ⟨n, hn⟩ := shift_in hs0 hbu
  set c : ℝ := b + n * s
  have hcB : c ∈ B := h.multB hs n hb
  have hsub (S : Set ℝ) (t : ℝ) : S ∩ Ioc (t - s) t ⊆ Ioc (t - s) (t - s + s) := by
    rw [sub_add_cancel]; exact inter_subset_right
  let PB (t : ℝ) : Set (AddCircle s) := projected (T := s) (B ∩ Ioc (t - s) t)
  let PA : Set (AddCircle s) := projected (T := s) (A ∩ Ioc (x - s) x)
  have hPBm (t : ℝ) : MeasurableSet (PB t) :=
    projected_measurable (h.measB.inter measurableSet_Ioc) (hsub B t)
  have hPAm : MeasurableSet PA := projected_measurable (h.measA.inter measurableSet_Ioc) (hsub A x)
  have hPBv (t : ℝ) : (volume (PB t)).toReal = wnd B s t := by
    rw [wnd_eq h.measB h0B hs0.le, projected_volume (h.measB.inter measurableSet_Ioc) (hsub B t)]
  have hPAv : (volume PA).toReal = wnd A s x := by
    rw [wnd_eq h.measA h.nonneg hs0.le,
      projected_volume (h.measA.inter measurableSet_Ioc) (hsub A x)]
  let tr (S : Set (AddCircle s)) : Set (AddCircle s) := (fun z => z + (c : AddCircle s)) ⁻¹' S
  have htrm (S : Set (AddCircle s)) (hS : MeasurableSet S) : MeasurableSet (tr S) :=
    hS.preimage (measurable_id.add_const _)
  have htrv (S : Set (AddCircle s)) : volume (tr S) = volume S := measure_preimage_add_right _ _ _
  have key := W0PeriodKneser.borel_missing_axis (Q := Unit) (fun _ => tr (PB u)) (fun _ => PA)
    (fun _ => tr (PB (u + x))) (fun _ => htrm _ (hPBm u)) (fun _ => hPAm)
    (by
      change (0 : AddCircle s) + c ∈ PB u
      rw [zero_add]
      exact ⟨c, ⟨hcB, hn⟩, rfl⟩)
    (by
      obtain ⟨m, hm⟩ := shift_in hs0 hx
      refine ⟨0 + m * s, ⟨h.mult hs m h.zero, hm⟩, ?_⟩
      rw [zero_add, ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero])
    (by
      rintro - - z w hz ⟨y, ⟨hyA, hy⟩, rfl⟩
      obtain ⟨b', ⟨hb', hbI⟩, hbz⟩ := hz
      change z + (y : AddCircle s) + c ∈ PB (u + x)
      have e : z + (y : AddCircle s) + c = ((b' + y : ℝ) : AddCircle s) := by
        have hbz' : (b' : AddCircle s) = z + c := hbz
        rw [AddCircle.coe_add _ b' y, hbz']; abel
      rw [e]
      have hm := h.addB b' hb' y hyA
      by_cases hlt : u + x - s < b' + y
      · exact ⟨_, ⟨hm, hlt, add_le_add hbI.2 hy.2⟩, rfl⟩
      · refine ⟨b' + y + s, ⟨h.addB _ hm _ hs, ?_, ?_⟩, ?_⟩
        · linarith [hbI.1, hy.1]
        · linarith
        · rw [AddCircle.coe_add, AddCircle.coe_period, add_zero])
    (((1 : ℝ) : AddCircle s) - c)
    (by
      intro hm
      change ((1 : ℝ) : AddCircle s) - c + c ∈ PB (u + x) at hm
      rw [sub_add_cancel] at hm
      obtain ⟨y, ⟨hyB, hy⟩, hy1⟩ := hm
      have hz : ((y - 1 : ℝ) : AddCircle s) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]; exact hy1
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff s).1 hz
      rw [zsmul_eq_mul] at hk
      have hk1 : (k : ℝ) < 1 := by
        by_contra hge
        nlinarith [hy.2, not_lt.1 hge]
      have hk0 : k ≤ 0 := by
        have : k < 1 := by exact_mod_cast hk1
        omega
      have hkn : ((-k).toNat : ℝ) = -(k : ℝ) := by
        have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      apply h.avoid
      have := h.multB hs (-k).toNat hyB
      rw [hkn] at this
      convert this using 1
      linarith)
  simp only [Finset.univ_unique, Finset.sum_singleton, htrv] at key
  rw [hPBv, hPAv, hPBv] at key
  exact key

/-- Formula (J), in superadditive form. -/
theorem window (hs0 : 0 < s) (hs : s ∈ A) {τ u x : ℝ} (hτ : ∀ ε > 0, ∃ b ∈ B, b < τ + ε)
    (hu : τ ≤ u) (hx : 0 ≤ x) (hux : u + x ≤ 1 + s) :
    wnd B s u + wnd A s x ≤ wnd B s (u + x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases hxe : x ≤ ε / 2
  · linarith [wnd_le_self A s hx, wnd_down B s (show u ≤ u + x by linarith)]
  obtain ⟨b, hb, hbτ⟩ := hτ (ε / 8) (by linarith)
  have hh := h.window_strict hs0 hs (u := u + ε / 8) (x := x - ε / 4) ⟨b, hb, by linarith⟩
    (by linarith) (by linarith)
  have h1 := wnd_down B s (show u ≤ u + ε / 8 by linarith)
  have h2 := wnd_up A s (show x - ε / 4 ≤ x by linarith)
  have h3 := wnd_down B s (show u + ε / 8 + (x - ε / 4) ≤ u + x by linarith)
  linarith

end WPair

end Erdos361.Paper.Scalar
end
