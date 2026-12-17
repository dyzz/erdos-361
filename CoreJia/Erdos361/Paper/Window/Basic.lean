module
public import Erdos361.W0.SingleBand
public import Erdos361.W0.Completion
public import Erdos361.W0.QuotientModel
public import Erdos361.W0.FiniteKneser
public import Erdos361.W0.TimeDirection

@[expose] public section


/-!
# §5, the window lemma: the interface of a completed family

`Win L a G T`: the prefix mass `G` of a completed family, in the time unit `1/L` (the forbidden
target sits at time `L`), with least positive time `a` and set of times `T`.  The fields are the
tools of §5: slices, reflection, centre bound, windows of an arbitrary clock.

* `win_of_model`, `Win.scale`: every admissible family supplies such data in any unit;
* `Win.Z1`, `Win.Z3`, `Win.Z3k`, `Win.Z4`: the inequalities with these names in §5
  (`Z2` is in `Window/Average.lean`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace Erdos361.Paper.Window
open Erdos361.W0Contract Erdos361.W0Completion Erdos361.W0Foundations
open Erdos361.W0RootWindows Erdos361.W0ReflectionMass Erdos361.W0Model
open Erdos361.W0QuotientModel Erdos361.W0TimeDirection

structure Win (L a : ℝ) (G : ℝ → ℝ) (T : Set ℝ) : Prop where
  L_pos : 0 < L
  a_pos : 0 < a
  a_half : a ≤ L / 2
  nonneg : ∀ t, 0 ≤ G t
  mono : ∀ {x y : ℝ}, x ≤ y → G x ≤ G y
  lip : ∀ {x y : ℝ}, x ≤ y → G y - G x ≤ y - x
  low : ∀ {t : ℝ}, t ≤ a → G t = 0
  refl : ∀ t, G (L - t) - G t = L / 2 - t
  time_mul : ∀ k : ℕ, (k : ℝ) * a ∈ T
  time_add : ∀ {s t : ℝ}, s ∈ T → t ∈ T → s + t ∈ T
  time_ex : ∀ {x y : ℝ}, x ≤ y → G x < G y → ∃ t ∈ T, x ≤ t ∧ t ≤ y
  /-- slices: two closed intervals containing a time each -/
  slice : ∀ {x y u v : ℝ}, (∃ t ∈ T, x ≤ t ∧ t ≤ y) → (∃ t ∈ T, u ≤ t ∧ t ≤ v) →
    (G y - G x) + (G v - G u) ≤ G (y + v) - G (x + u)
  /-- superadditivity of the window of a clock `s` -/
  window : ∀ {s x y : ℝ}, s ∈ T → 0 < s → s ≤ L / 2 → 0 ≤ x → 0 ≤ y → x + y ≤ L + s →
    (G x - G (x - s)) + (G y - G (y - s)) ≤ G (x + y) - G (x + y - s)
  wmono : ∀ {s x y : ℝ}, s ∈ T → x ≤ y → G x - G (x - s) ≤ G y - G (y - s)
  /-- centre bound, centre `c = (L - t)/n` -/
  center : ∀ {t c b d : ℝ} {n : ℕ}, t ∈ T → 2 ≤ n → (n : ℝ) * c + t = L → b ≤ d →
    G d - G b ≤ max (c - b) (d - c)

/-! ## From a model -/

section Model
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ}

theorem center_bound (hΩ : Admissible Ω) (hz : ∀ g : Q, (0 : ℝ) ∈ Ω g → g = 0) {n : ℕ}
    (hn : 2 ≤ n) {t c b d : ℝ} {g : Q} (ht : t ∈ completed Ω g) (hc : (n : ℝ) * c + t = 1)
    (hbd : b ≤ d) :
    prefixMass (completed Ω) d - prefixMass (completed Ω) b ≤ max (c - b) (d - c) := by
  set R := max (c - b) (d - c)
  have r1 : c - b ≤ R := le_max_left _ _
  have r2 : d - c ≤ R := le_max_right _ _
  have hR : 0 ≤ R := by linarith
  have he : (∫ x in -R..R, Erdos361.W0MeasuredFibers.density (W0SingleBand.shifted Ω c) x) =
      prefixMass (completed Ω) (c + R) - prefixMass (completed Ω) (c - R) := by
    simp_rw [W0SingleBand.shifted_density]
    rw [intervalIntegral.integral_comp_add_right, ← slice_integral hΩ]
    congr 1 <;> congr 1 <;> ring
  have hmass : prefixMass (completed Ω) (c + R) - prefixMass (completed Ω) (c - R) ≤ R := by
    by_contra hh
    have hp := W0CentralFilling.dense_symmetric_sums (W0SingleBand.shifted_measurable hΩ c) hR
      (by rw [he]; exact lt_of_not_ge hh) n hn (-g)
    have hm := completed_additive hΩ hz (W0SingleBand.shifted_sums_mem hΩ hz c n hp) ht
    simp only [zero_add, hc, neg_add_cancel] at hm
    exact completed_avoids hm
  have h1 := prefixMass_mono (completed Ω) (by linarith : c - R ≤ b)
  have h2 := prefixMass_mono (completed Ω) (by linarith : d ≤ c + R)
  linarith

theorem mass_above_one (hΩ : Admissible Ω) {t : ℝ} (ht : 1 ≤ t) :
    prefixMass (completed Ω) t = t - 1 / 2 := by
  have h1 := mass_one hΩ
  have h2 := slice_integral hΩ 1 t
  have h3 : (∫ x in (1 : ℝ)..t, density Ω x) = ∫ _x in (1 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le ht fun x hx => ?_
    have : ∀ g : Q, occupancy Ω g x = 1 := fun g => by
      have : x ∈ completed Ω g := Or.inr (Or.inr (Or.inr hx.1))
      simp [occupancy, this]
    have hc : (Fintype.card Q : ℝ) ≠ 0 := (card_pos' (Q := Q)).ne'
    simp [density, this, hc]
  rw [h3, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

theorem win_of_model (hΩ : Admissible Ω) (hz : ∀ g : Q, (0 : ℝ) ∈ Ω g → g = 0) {a : ℝ} {σ : Q}
    (ha : 0 < a) (hroot : a ∈ Ω σ) (ha2 : a ≤ 1 / 2) (hmin : ∀ g t, t ∈ Ω g → 0 < t → a ≤ t) :
    Win 1 a (prefixMass (completed Ω)) {t | ∃ g, t ∈ completed Ω g} where
  L_pos := one_pos
  a_pos := ha
  a_half := ha2
  nonneg := prefixMass_nonneg _
  mono := fun h => prefixMass_mono _ h
  lip := fun h => by have := prefixMass_lipschitz (completed Ω) h; linarith
  low := fun {t} ht => le_antisymm
    ((prefixMass_mono _ ht).trans (mass_at_minimum hΩ ha2 hmin).le) (prefixMass_nonneg _ _)
  refl := fun t => by
    rcases lt_or_ge t 0 with h | h
    · rw [mass_nonpos h.le, mass_above_one hΩ (by linarith)]; ring
    rcases le_or_gt t 1 with h' | h'
    · exact mass_reflection hΩ h h'
    · rw [mass_nonpos (by linarith : 1 - t ≤ 0), mass_above_one hΩ h'.le]; ring
  time_mul := fun k => ⟨k • σ, completed_contains hΩ _ (multiple_mem hΩ hroot k)⟩
  time_add := fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g + h, completed_additive hΩ hz hg hh⟩
  time_ex := fun hxy h => by
    obtain ⟨g, t, ht, h1, h2⟩ := positive_slice_nonempty hΩ hxy h
    exact ⟨t, ⟨g, ht⟩, h1, h2⟩
  slice := fun ⟨t, ⟨g, ht⟩, h1, h2⟩ ⟨s, ⟨h, hs⟩, h3, h4⟩ =>
    slice_sum hΩ hz ⟨g, t, ht, h1, h2⟩ ⟨h, s, hs, h3, h4⟩
  window := fun {s x y} ⟨g, hs⟩ hs0 hs2 hx hy hxy => by
    have hs' : s ∈ Ω g := by
      have : s ∈ completed Ω g ∩ Icc 0 (1 / 2) := ⟨hs, hs0.le, hs2⟩
      rw [completed_low hΩ] at this
      exact this.1
    -- the endpoint `x + y = 1 + s` by continuity
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rcases hy.eq_or_lt with h0 | h0
    · subst h0
      rw [add_zero, mass_nonpos (le_refl (0 : ℝ)), mass_nonpos (by linarith : (0 : ℝ) - s ≤ 0)]
      linarith
    set δ := min y (ε / 4)
    have hδ : 0 < δ := lt_min h0 (by linarith)
    have d1 : δ ≤ y := min_le_left _ _
    have d2 : δ ≤ ε / 4 := min_le_right _ _
    have h := Erdos361.W0ExtendedWindow.window_sum_extended hΩ hz hs0 hs' hx
      (by linarith : 0 ≤ y - δ) (by linarith)
    have l1 := prefixMass_lipschitz (completed Ω) (by linarith : y - δ ≤ y)
    have m1 := prefixMass_mono (completed Ω) (by linarith : y - δ - s ≤ y - s)
    have m2 := prefixMass_mono (completed Ω) (by linarith : x + (y - δ) ≤ x + y)
    have l2 := prefixMass_lipschitz (completed Ω) (by linarith : x + (y - δ) - s ≤ x + y - s)
    linarith
  wmono := fun {s x y} ⟨g, hs⟩ hxy => by
    have h := slice_completed_anchor hΩ hz hs (by linarith : x - s ≤ y - s)
    rw [sub_add_cancel, sub_add_cancel] at h
    linarith
  center := fun ⟨g, ht⟩ hn hc hbd => center_bound hΩ hz hn ht hc hbd

end Model

/-! ## Change of unit -/

theorem Win.scale {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ} (h : Win L a G T) {c : ℝ} (hc : 0 < c) :
    Win (c * L) (c * a) (fun t => c * G (t / c)) {t | t / c ∈ T} := by
  have hc' := hc.ne'
  have le' : ∀ {x y : ℝ}, x ≤ y → x / c ≤ y / c := fun hxy => div_le_div_of_nonneg_right hxy hc.le
  have key : ∀ {X Y : ℝ}, X ≤ Y → c * X ≤ c * Y := fun hXY => mul_le_mul_of_nonneg_left hXY hc.le
  refine ⟨mul_pos hc h.L_pos, mul_pos hc h.a_pos, ?_, fun t => mul_nonneg hc.le (h.nonneg _),
    fun hxy => key (h.mono (le' hxy)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := key h.a_half; linarith
  · intro x y hxy
    have := key (h.lip (le' hxy))
    have e : c * (y / c - x / c) = y - x := by field_simp
    linarith
  · intro t ht
    rw [h.low ((div_le_iff₀ hc).mpr (by linarith)), mul_zero]
  · intro t
    have := h.refl (t / c)
    have e : (c * L - t) / c = L - t / c := by field_simp
    have e2 : c * (L / 2 - t / c) = c * L / 2 - t := by field_simp
    change c * G ((c * L - t) / c) - c * G (t / c) = _
    rw [e, ← mul_sub, this, e2]
  · intro k
    change (k : ℝ) * (c * a) / c ∈ T
    rw [show (k : ℝ) * (c * a) / c = k * a by field_simp]
    exact h.time_mul k
  · intro s t hs ht
    change (s + t) / c ∈ T
    rw [add_div]; exact h.time_add hs ht
  · intro x y hxy hlt
    obtain ⟨t, ht, h1, h2⟩ := h.time_ex (le' hxy) (lt_of_mul_lt_mul_left hlt hc.le)
    refine ⟨c * t, ?_, (div_le_iff₀' hc).mp h1, (le_div_iff₀' hc).mp h2⟩
    change c * t / c ∈ T
    rwa [mul_div_cancel_left₀ _ hc']
  · rintro x y u v ⟨t, ht, h1, h2⟩ ⟨s, hs, h3, h4⟩
    have := key (h.slice ⟨t / c, ht, le' h1, le' h2⟩ ⟨s / c, hs, le' h3, le' h4⟩)
    rw [← add_div, ← add_div] at this
    change c * _ - c * _ + (c * _ - c * _) ≤ c * _ - c * _
    linarith
  · intro s x y hs h0 h2 hx hy hxy
    have := key (h.window hs (div_pos h0 hc) ((div_le_iff₀ hc).mpr (by linarith))
      (div_nonneg hx hc.le) (div_nonneg hy hc.le)
      (by rw [← add_div, div_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hc']; linarith))
    rw [← add_div, ← sub_div, ← sub_div, ← sub_div] at this
    change c * _ - c * _ + (c * _ - c * _) ≤ c * _ - c * _
    linarith
  · intro s x y hs hxy
    have := key (h.wmono hs (le' hxy))
    rw [← sub_div, ← sub_div] at this
    change c * _ - c * _ ≤ c * _ - c * _
    linarith
  · intro t e b d n ht hn he hbd
    have := key (h.center (c := e / c) ht hn (by
      rw [← mul_div_assoc, ← add_div, he, mul_div_cancel_left₀ _ hc']) (le' hbd))
    rw [← sub_div, ← sub_div, max_div_div_right hc.le, mul_div_cancel₀ _ hc'] at this
    change c * _ - c * _ ≤ _
    linarith

/-! ## Z1, Z3, Z4 -/

namespace Win
variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

theorem time_a (h : Win L a G T) : a ∈ T := by simpa using h.time_mul 1
theorem time_zero (h : Win L a G T) : (0 : ℝ) ∈ T := by simpa using h.time_mul 0

/-- `G` beyond the target. -/
theorem high (h : Win L a G T) {t : ℝ} (ht : L ≤ t) : G t = t - L / 2 := by
  have h1 := h.refl (L - t)
  rw [sub_sub_cancel, h.low (by linarith [h.a_pos] : L - t ≤ a)] at h1
  linarith

/-- The window of the clock `a`. -/
theorem win_a (h : Win L a G T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ L + a) :
    (G x - G (x - a)) + (G y - G (y - a)) ≤ G (x + y) - G (x + y - a) :=
  h.window h.time_a h.a_pos h.a_half hx hy hxy

/-- The window of the multiple `k a`. -/
theorem win_k (h : Win L a G T) {k : ℕ} (hk : 0 < k) (hk2 : (k : ℝ) * a ≤ L / 2) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ L + k * a) :
    (G x - G (x - k * a)) + (G y - G (y - k * a)) ≤ G (x + y) - G (x + y - k * a) :=
  h.window (h.time_mul k) (mul_pos (by exact_mod_cast hk) h.a_pos) hk2 hx hy hxy

theorem wmono_a (h : Win L a G T) {x y : ℝ} (hxy : x ≤ y) :
    G x - G (x - a) ≤ G y - G (y - a) := h.wmono h.time_a hxy

private theorem list_window (h : Win L a G T) {s : ℝ} (hs : s ∈ T) (h0 : 0 < s) (h2 : s ≤ L / 2) :
    ∀ l : List ℝ, (∀ t ∈ l, 0 ≤ t) → l.sum ≤ L + s →
      0 ≤ l.sum ∧ (l.map fun t => G t - G (t - s)).sum ≤ G l.sum - G (l.sum - s) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨le_rfl, ?_⟩
    simp only [List.map_nil, List.sum_nil]
    linarith [h.mono (by linarith : (0 : ℝ) - s ≤ 0)]
  | cons t l ih =>
    intro hl hsum
    rw [List.sum_cons] at hsum
    have ht := hl t (by simp)
    obtain ⟨i1, i2⟩ := ih (fun u hu => hl u (by simp [hu])) (by linarith)
    refine ⟨by rw [List.sum_cons]; linarith, ?_⟩
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    linarith [h.window hs h0 h2 ht i1 hsum]

private theorem list_reduce (h : Win L a G T) {s : ℝ} :
    ∀ (l : List ℝ) (e : ℝ), (∀ t ∈ l, 0 ≤ t) → 0 ≤ e → e ≤ l.sum →
      ∃ l' : List ℝ, (∀ t ∈ l', 0 ≤ t) ∧ l'.sum = l.sum - e ∧
        (l.map fun t => G t - G (t - s)).sum ≤ (l'.map fun t => G t - G (t - s)).sum + e := by
  intro l
  induction l with
  | nil =>
    intro e _ h0 h1
    have : e = 0 := le_antisymm (by simpa using h1) h0
    exact ⟨[], by simp, by simp [this], by simp [this]⟩
  | cons t l ih =>
    intro e hl h0 h1
    rw [List.sum_cons] at h1
    have ht := hl t (by simp)
    set m := min t e
    have m1 : m ≤ t := min_le_left _ _
    have m2 : m ≤ e := min_le_right _ _
    have m0 : 0 ≤ m := le_min ht h0
    have hs0 : 0 ≤ l.sum := List.sum_nonneg fun u hu => hl u (by simp [hu])
    obtain ⟨l', a1, a2, a3⟩ := ih (e - m) (fun u hu => hl u (by simp [hu])) (by linarith) (by
      rcases min_choice t e with hc | hc
      · change m = t at hc; linarith
      · change m = e at hc; linarith)
    refine ⟨(t - m) :: l', ?_, by rw [List.sum_cons, List.sum_cons, a2]; ring, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · linarith
      · exact a1 u hu
    · simp only [List.map_cons, List.sum_cons]
      linarith [h.lip (by linarith : t - m ≤ t), h.mono (by linarith : t - m - s ≤ t - s)]

/-- **(Z1)** for an arbitrary clock `s`. -/
theorem Z1s (h : Win L a G T) {s : ℝ} (hs : s ∈ T) (h0 : 0 < s) (h2 : s ≤ L / 2) (l : List ℝ)
    (hl : ∀ t ∈ l, 0 ≤ t) :
    (l.map fun t => G t - G (t - s)).sum ≤ max s (l.sum - L) := by
  rcases le_total l.sum (L + s) with hle | hle
  · have := (h.list_window hs h0 h2 l hl hle).2
    exact le_max_of_le_left (by linarith [h.lip (by linarith : l.sum - s ≤ l.sum)])
  · obtain ⟨l', a1, a2, a3⟩ := h.list_reduce (s := s) l (l.sum - (L + s)) hl (by linarith)
      (by linarith [h.L_pos])
    have := (h.list_window hs h0 h2 l' a1 (by linarith)).2
    exact le_max_of_le_right (by linarith [h.lip (by linarith : l'.sum - s ≤ l'.sum)])

/-- **(Z1)** for the least time `a`. -/
theorem Z1 (h : Win L a G T) (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t) :
    (l.map fun t => G t - G (t - a)).sum ≤ max a (l.sum - L) :=
  h.Z1s h.time_a h.a_pos h.a_half l hl

/-- (Z3) with the anchor `k a`. -/
theorem Z3k (h : Win L a G T) {u v z : ℝ} (huv : u ≤ v) (hlt : G u < G v) (k : ℕ)
    (hz : k * a ≤ z) : G v - G u + (G z - G (k * a)) ≤ G (v + z) - G (u + k * a) :=
  h.slice (h.time_ex huv hlt) ⟨_, h.time_mul k, le_rfl, hz⟩

/-- **(Z3)** -/
theorem Z3 (h : Win L a G T) {u v z : ℝ} (huv : u ≤ v) (hlt : G u < G v) (hz : a ≤ z) :
    G v - G u + G z ≤ G (v + z) - G (u + a) := by
  have := h.Z3k huv hlt 1 (z := z) (by simpa using hz)
  rw [Nat.cast_one, one_mul, h.low le_rfl] at this
  linarith

/-- Two prefixes with anchors `r a`, `s a`. -/
theorem anchor (h : Win L a G T) (r s : ℕ) {u v : ℝ} (hu : r * a ≤ u) (hv : s * a ≤ v) :
    G u + G v ≤ G (u + v) - G ((r + s : ℕ) * a) + G (r * a) + G (s * a) := by
  have := h.slice ⟨_, h.time_mul r, le_rfl, hu⟩ ⟨_, h.time_mul s, le_rfl, hv⟩
  rw [← add_mul, ← Nat.cast_add] at this
  linarith

/-- `n`-fold dilation of a slice, shifted by `k a` (no condition on the slice). -/
theorem dilate (h : Win L a G T) {x y : ℝ} (hxy : x ≤ y) (n k : ℕ) :
    n * (G y - G x) ≤ G (n * y + k * a) - G (n * x + k * a) := by
  rcases (h.mono hxy).eq_or_lt with he | hlt
  · rw [he, sub_self, mul_zero, sub_nonneg]
    exact h.mono (by gcongr)
  · obtain ⟨t, ht, h1, h2⟩ := h.time_ex hxy hlt
    have hmul : ∀ n : ℕ, (n : ℝ) * t + k * a ∈ T := fun n => by
      induction n with
      | zero => simpa using h.time_mul k
      | succ n ih =>
        have := h.time_add ih ht
        rwa [show (n : ℝ) * t + k * a + t = ((n + 1 : ℕ) : ℝ) * t + k * a by push_cast; ring] at this
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := h.slice (x := n * x + k * a) (y := n * y + k * a) (u := x) (v := y)
        ⟨_, hmul n, by gcongr, by gcongr⟩ ⟨t, ht, h1, h2⟩
      rw [show (n : ℝ) * y + k * a + y = ((n + 1 : ℕ) : ℝ) * y + k * a by push_cast; ring,
        show (n : ℝ) * x + k * a + x = ((n + 1 : ℕ) : ℝ) * x + k * a by push_cast; ring] at hh
      push_cast at ih hh ⊢
      linarith

/-- **(Z4)** with `P = G D`, `w₀ = G D - G (D-a)`, `w₁ = G (D-a) - G (D-2a)`, `k = j + 1 + i`. -/
theorem Z4 (h : Win L a G T) {D e : ℝ} (he : e ≤ D) (hlt : G e < G D) (haD : a ≤ D) (j i : ℕ)
    (hk : ((j + 1 + i : ℕ) : ℝ) * a ≤ L - D) :
    2 * G D + i * (G D - G (D - a)) + j * (G (D - a) - G (D - a - a)) ≤
      D - a + max 0 (((j + 1 + i : ℕ) + 1 : ℝ) * a - (L - D)) +
        max 0 (L - D - e - (j + 1) * a) := by
  have ha := h.a_pos
  set k : ℕ := j + 1 + i with hkd
  have hkr : (k : ℝ) = j + 1 + i := by rw [hkd]; push_cast; ring
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  set H := L - D with hH
  -- the first step
  set z := max a (H - k * a) with hz
  have z1 : a ≤ z := le_max_left _ _
  have z2 : H - k * a ≤ z := le_max_right _ _
  have z3 : z - (H - k * a) = max 0 ((k + 1 : ℝ) * a - H) := by
    rw [hz, ← max_sub_sub_right, max_comm]; congr 1 <;> ring
  have s1 := h.Z3 he hlt z1
  have s2 := h.lip (by linarith : L - k * a ≤ D + z)
  have s3 := h.mono z2
  have s4 : G (H - j * a) - G (H - j * a - a) ≤
      G (e + a) - G e + max 0 (H - e - (j + 1) * a) := by
    rcases le_total (H - j * a) (e + a) with hc | hc
    · have := h.wmono_a hc
      rw [add_sub_cancel_right] at this
      linarith [le_max_left 0 (H - e - (j + 1) * a)]
    · have i1 := h.lip hc
      have i2 := h.mono (by linarith : e ≤ H - j * a - a)
      linarith [le_max_right 0 (H - e - (j + 1) * a)]
  -- telescoping in `l = j+1, …, k-1`
  have s5 : ∀ i' : ℕ, i' ≤ i →
      i' * (G D - G (D - a)) + G (H - (j + 1) * a) - G (H - (j + 1 + i') * a) ≤
        G (L - (j + 1) * a) - G (L - (j + 1 + i') * a) := by
    intro i'
    induction i' with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : (m : ℝ) + 1 ≤ i := by exact_mod_cast hm
      have i1 := ih (by omega)
      have p1 : (j + 1 + (m + 1)) * a ≤ k * a := by rw [hkr]; gcongr
      have i2 := h.win_a (x := D) (y := H - (j + 1 + m) * a) (by linarith) (by linarith) (by
        have : (0 : ℝ) ≤ (j + 1 + m) * a := by positivity
        linarith)
      rw [show D + (H - (j + 1 + m) * a) = L - (j + 1 + m) * a by rw [hH]; ring,
        show L - (j + 1 + m) * a - a = L - (j + 1 + (m + 1)) * a by ring,
        show H - (j + 1 + m) * a - a = H - (j + 1 + (m + 1)) * a by ring] at i2
      push_cast
      linarith
  have s5 := s5 i le_rfl
  rw [← hkr] at s5
  have r1 := h.refl ((j + 1) * a)
  have r2 := h.refl (D + j * a)
  rw [show L - (D + j * a) = H - j * a by rw [hH]; ring] at r2
  -- the last step
  have s6 : ∀ m : ℕ, m ≤ j →
      G D + m * (G (D - a) - G (D - a - a)) + G ((m + 1) * a) ≤ G (D + m * a) := by
    intro m
    induction m with
    | zero => intro _; simp [h.low le_rfl]
    | succ m ih =>
      intro hm
      have hm' : (m : ℝ) + 1 ≤ j := by exact_mod_cast hm
      have i1 := ih (by omega)
      have p1 : ((m : ℝ) + 1) * a ≤ k * a :=
        mul_le_mul_of_nonneg_right (by linarith) ha.le
      have i2 := h.win_a (x := D - a) (y := (m + 2) * a) (by linarith) (by positivity)
        (by linarith)
      rw [show D - a + (m + 2) * a = D + (m + 1) * a by ring,
        show D + (m + 1) * a - a = D + m * a by ring,
        show ((m : ℝ) + 2) * a - a = (m + 1) * a by ring] at i2
      push_cast
      rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
      linarith
  have s6 := s6 j le_rfl
  rw [show H - j * a - a = H - (j + 1) * a by ring] at s4
  linarith

end Win
end Erdos361.Paper.Window
end
