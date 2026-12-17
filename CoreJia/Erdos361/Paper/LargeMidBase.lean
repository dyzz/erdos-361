module
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# Two prefixes and convexity of the quadratic bounds

This part applies to both ranges of the leading mass.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos361.Paper.Mid
open Finset

/-! ## The arithmetic sums -/

/-- `F(A,b) = z ∑_{i=1}^N (b - i z A)₊`. -/
def F (z : ℝ) (N : ℕ) (A b : ℝ) : ℝ := z * ∑ i ∈ range N, max 0 (b - ((i : ℝ) + 1) * (z * A))

/-- `b²/(2A)`. -/
def q (A b : ℝ) : ℝ := b ^ 2 / (2 * A)

theorem F_nonneg {z : ℝ} (hz : 0 ≤ z) (N : ℕ) (A b : ℝ) : 0 ≤ F z N A b :=
  mul_nonneg hz (sum_nonneg fun _ _ => le_max_left _ _)

theorem q_nonneg {A : ℝ} (hA : 0 ≤ A) (b : ℝ) : 0 ≤ q A b := by unfold q; positivity

theorem F_anti {z : ℝ} (hz : 0 ≤ z) (N : ℕ) {A A' : ℝ} (h : A ≤ A') (b : ℝ) :
    F z N A' b ≤ F z N A b := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => max_le_max le_rfl ?_) hz
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hz) (by positivity : (0:ℝ) ≤ (i:ℝ) + 1)
  linarith

theorem F_zero {z : ℝ} (hz : 0 ≤ z) (N : ℕ) {A b : ℝ} (hA : 0 ≤ A) (hb : b ≤ 0) : F z N A b = 0 := by
  unfold F
  rw [sum_eq_zero, mul_zero]
  intro i _
  have : 0 ≤ ((i : ℝ) + 1) * (z * A) := by positivity
  exact max_eq_left (by linarith)

theorem arith_le {u : ℝ} (hu : 0 ≤ u) (N : ℕ) : ∀ b : ℝ,
    2 * u * ∑ i ∈ range N, max 0 (b - ((i : ℝ) + 1) * u) ≤ (max 0 (b - u / 2)) ^ 2 := by
  induction N with
  | zero => intro b; simp
  | succ N ih =>
    intro b
    rw [sum_range_succ']
    have e : ∑ i ∈ range N, max 0 (b - (((i + 1 : ℕ) : ℝ) + 1) * u) =
        ∑ i ∈ range N, max 0 ((b - u) - ((i : ℝ) + 1) * u) :=
      sum_congr rfl fun i _ => by congr 1; push_cast; ring
    rw [e, mul_add]
    have := ih (b - u)
    push_cast
    rw [show b - (0 + 1) * u = b - u by ring]
    refine (add_le_add_left this _).trans ?_
    rcases le_total (b - u) 0 with h | h
    · rw [max_eq_left h, max_eq_left (by linarith : b - u - u / 2 ≤ 0)]
      simp
    · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ b - u / 2)]
      rcases le_total (b - u - u / 2) 0 with h' | h'
      · rw [max_eq_left h']; nlinarith [sq_nonneg (b - u - u / 2)]
      · rw [max_eq_right h']; nlinarith

theorem F_le_q {z A : ℝ} (hz : 0 < z) (hA : 0 < A) (N : ℕ) (b : ℝ) :
    F z N A b ≤ q A (b - z * A / 2) := by
  have h := arith_le (mul_pos hz hA).le N b
  have h2 : (max 0 (b - z * A / 2)) ^ 2 ≤ (b - z * A / 2) ^ 2 := by
    rcases le_total (b - z * A / 2) 0 with h | h
    · rw [max_eq_left h]; simpa using sq_nonneg (b - z * A / 2)
    · rw [max_eq_right h]
  unfold F q
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem arith_ge {u : ℝ} (hu : 0 ≤ u) (N : ℕ) : ∀ w : ℝ, 0 ≤ w → w ≤ ((N : ℝ) + 1) * u →
    w ^ 2 - u * w ≤ 2 * u * ∑ i ∈ range N, max 0 (w - ((i : ℝ) + 1) * u) := by
  induction N with
  | zero => intro w h0 h; simp at h ⊢; nlinarith
  | succ N ih =>
    intro w h0 h
    push_cast at h
    rcases le_total w u with h1 | h1
    · have : 0 ≤ ∑ i ∈ range (N + 1), max 0 (w - ((i : ℝ) + 1) * u) :=
        sum_nonneg fun _ _ => le_max_left _ _
      have := mul_nonneg (by linarith : 0 ≤ 2 * u) this
      nlinarith
    · rw [sum_range_succ']
      have e : ∑ i ∈ range N, max 0 (w - (((i + 1 : ℕ) : ℝ) + 1) * u) =
          ∑ i ∈ range N, max 0 ((w - u) - ((i : ℝ) + 1) * u) :=
        sum_congr rfl fun i _ => by congr 1; push_cast; ring
      rw [e, mul_add]
      have := ih (w - u) (by linarith) (by linarith)
      push_cast
      rw [show w - (0 + 1) * u = w - u by ring, max_eq_right (by linarith : 0 ≤ w - u)]
      nlinarith

/-- `F(A,w) + zw/2 ≥ w²/(2A)` as soon as all terms are present. -/
theorem F_ge {z A w : ℝ} (hz : 0 < z) (hA : 0 < A) (N : ℕ) (hw : 0 ≤ w)
    (h : w ≤ ((N : ℝ) + 1) * (z * A)) : w ^ 2 / (2 * A) - z * w / 2 ≤ F z N A w := by
  have h := arith_ge (mul_pos hz hA).le N w hw h
  unfold F
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

/-- Positive parts over a prefix, controlled by the prefix sums. -/
theorem prefix_pos (b c : ℕ → ℝ) (hb : Monotone b) (X : ℝ) (n : ℕ)
    (h : ∀ k ≤ n, ∑ i ∈ range k, c i ≤ ∑ i ∈ range k, b i) :
    ∑ i ∈ range n, max 0 (X - b i) ≤ ∑ i ∈ range n, max 0 (X - c i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases le_total (X - b n) 0 with h1 | h1
    · rw [sum_range_succ, sum_range_succ, max_eq_left h1]
      have := ih fun k hk => h k (by omega)
      linarith [le_max_left 0 (X - c n)]
    · calc ∑ i ∈ range (n + 1), max 0 (X - b i) = ∑ i ∈ range (n + 1), (X - b i) :=
            sum_congr rfl fun i hi => max_eq_right (by
              have := hb (Nat.lt_succ_iff.mp (mem_range.mp hi)); linarith)
        _ ≤ ∑ i ∈ range (n + 1), (X - c i) := by
            rw [sum_sub_distrib, sum_sub_distrib]; linarith [h (n + 1) le_rfl]
        _ ≤ _ := sum_le_sum fun i _ => le_max_right _ _

theorem sum_le_F {z A b : ℝ} (hz : 0 ≤ z) {n N : ℕ} (hn : n ≤ N) :
    z * ∑ i ∈ range n, max 0 (b - ((i : ℝ) + 1) * (z * A)) ≤ F z N A b :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    fun _ _ _ => le_max_left _ _) hz

/-! ## Convexity -/

/-- Joint convexity on the half plane `A > 0`. -/
def CK (K : ℝ → ℝ → ℝ) : Prop := ∀ A₁ A₂ b₁ b₂ s : ℝ, 0 < A₁ → 0 < A₂ → 0 ≤ s → s ≤ 1 →
  K ((1 - s) * A₁ + s * A₂) ((1 - s) * b₁ + s * b₂) ≤ (1 - s) * K A₁ b₁ + s * K A₂ b₂

/-- Affine functions of one variable. -/
def Af (g : ℝ → ℝ) : Prop := ∀ u v s : ℝ, g ((1 - s) * u + s * v) = (1 - s) * g u + s * g v

theorem max_cvx (x y s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    max 0 ((1 - s) * x + s * y) ≤ (1 - s) * max 0 x + s * max 0 y := by
  have h2 : 0 ≤ 1 - s := by linarith
  refine max_le (by positivity) ?_
  have := mul_le_mul_of_nonneg_left (le_max_right 0 x) h2
  have := mul_le_mul_of_nonneg_left (le_max_right 0 y) h0
  linarith

theorem CK_pos : CK fun _ b => max 0 b := fun _ _ b₁ b₂ s _ _ h0 h1 => max_cvx b₁ b₂ s h0 h1

theorem CK_F {z : ℝ} (hz : 0 ≤ z) (N : ℕ) : CK (F z N) := by
  intro A₁ A₂ b₁ b₂ s _ _ h0 h1
  unfold F
  have : ∑ i ∈ range N, max 0 ((1 - s) * b₁ + s * b₂ - ((i : ℝ) + 1) * (z * ((1 - s) * A₁ + s * A₂)))
      ≤ ∑ i ∈ range N, ((1 - s) * max 0 (b₁ - ((i : ℝ) + 1) * (z * A₁)) +
        s * max 0 (b₂ - ((i : ℝ) + 1) * (z * A₂))) := by
    refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (max_cvx _ _ s h0 h1)
    congr 1; ring
  refine (mul_le_mul_of_nonneg_left this hz).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring

theorem CK_q : CK q := by
  intro A₁ A₂ b₁ b₂ s h1 h2 h0 h3
  have h4 : 0 ≤ 1 - s := by linarith
  have hA : 0 < (1 - s) * A₁ + s * A₂ := by
    rcases h0.eq_or_lt with rfl | h
    · simpa using h1
    · have := mul_pos h h2; have := mul_nonneg h4 h1.le; linarith
  unfold q
  have key : (1 - s) * (b₁ ^ 2 / (2 * A₁)) + s * (b₂ ^ 2 / (2 * A₂)) -
      ((1 - s) * b₁ + s * b₂) ^ 2 / (2 * ((1 - s) * A₁ + s * A₂)) =
      (1 - s) * s * (b₁ * A₂ - b₂ * A₁) ^ 2 / (2 * A₁ * A₂ * ((1 - s) * A₁ + s * A₂)) := by
    field_simp; ring
  have : 0 ≤ (1 - s) * s * (b₁ * A₂ - b₂ * A₁) ^ 2 / (2 * A₁ * A₂ * ((1 - s) * A₁ + s * A₂)) := by
    positivity
  linarith

/-- One coordinate: an affine function plus three convex terms is checked at the endpoints. -/
theorem one {K₁ K₂ K₃ : ℝ → ℝ → ℝ} (k₁ : CK K₁) (k₂ : CK K₂) (k₃ : CK K₃)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    {C A₁ B₁ A₂ B₂ A₃ B₃ : ℝ → ℝ} (aC : Af C) (a₁ : Af A₁) (b₁ : Af B₁) (a₂ : Af A₂) (b₂ : Af B₂)
    (a₃ : Af A₃) (b₃ : Af B₃) {u v x : ℝ} (hu : u ≤ x) (hv : x ≤ v)
    (pu : 0 < A₁ u ∧ 0 < A₂ u ∧ 0 < A₃ u) (pv : 0 < A₁ v ∧ 0 < A₂ v ∧ 0 < A₃ v)
    (eu : C u + c₁ * K₁ (A₁ u) (B₁ u) + c₂ * K₂ (A₂ u) (B₂ u) + c₃ * K₃ (A₃ u) (B₃ u) ≤ 0)
    (ev : C v + c₁ * K₁ (A₁ v) (B₁ v) + c₂ * K₂ (A₂ v) (B₂ v) + c₃ * K₃ (A₃ v) (B₃ v) ≤ 0) :
    C x + c₁ * K₁ (A₁ x) (B₁ x) + c₂ * K₂ (A₂ x) (B₂ x) + c₃ * K₃ (A₃ x) (B₃ x) ≤ 0 := by
  obtain ⟨s, s0, s1, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * u + s * v := by
    rcases hu.eq_or_lt with rfl | h
    · exact ⟨0, le_rfl, zero_le_one, by ring⟩
    · have : 0 < v - u := by linarith
      refine ⟨(x - u) / (v - u), div_nonneg (by linarith) this.le,
        (div_le_one this).mpr (by linarith), ?_⟩
      field_simp; ring
  rw [aC, a₁, b₁, a₂, b₂, a₃, b₃]
  have i₁ := mul_le_mul_of_nonneg_left (k₁ _ _ (B₁ u) (B₁ v) s pu.1 pv.1 s0 s1) hc₁
  have i₂ := mul_le_mul_of_nonneg_left (k₂ _ _ (B₂ u) (B₂ v) s pu.2.1 pv.2.1 s0 s1) hc₂
  have i₃ := mul_le_mul_of_nonneg_left (k₃ _ _ (B₃ u) (B₃ v) s pu.2.2 pv.2.2 s0 s1) hc₃
  have j₁ := mul_nonneg (by linarith : 0 ≤ 1 - s) (neg_nonneg.mpr eu)
  have j₂ := mul_nonneg s0 (neg_nonneg.mpr ev)
  linarith

/-- Multi-affine functions of three variables. -/
structure MA (g : ℝ → ℝ → ℝ → ℝ) : Prop where
  fst : ∀ x z, Af fun r => g r x z
  snd : ∀ r z, Af fun x => g r x z
  trd : ∀ r x, Af fun z => g r x z

/-- A box is checked at its eight vertices. -/
theorem box3 {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    {C A₁ B₁ A₂ B₂ A₃ B₃ : ℝ → ℝ → ℝ → ℝ} (aC : MA C) (a₁ : MA A₁) (b₁ : MA B₁) (a₂ : MA A₂)
    (b₂ : MA B₂) (a₃ : MA A₃) (b₃ : MA B₃) {r₁ r₂ x₁ x₂ z₁ z₂ : ℝ}
    (pos : ∀ r x z, r₁ ≤ r → r ≤ r₂ → x₁ ≤ x → x ≤ x₂ → z₁ ≤ z → z ≤ z₂ →
      0 < A₁ r x z ∧ 0 < A₂ r x z ∧ 0 < A₃ r x z)
    (vert : ∀ r x z, (r = r₁ ∨ r = r₂) → (x = x₁ ∨ x = x₂) → (z = z₁ ∨ z = z₂) →
      C r x z + c₁ * q (A₁ r x z) (B₁ r x z) + c₂ * q (A₂ r x z) (B₂ r x z) +
        c₃ * q (A₃ r x z) (B₃ r x z) ≤ 0)
    {r x z : ℝ} (hr₁ : r₁ ≤ r) (hr₂ : r ≤ r₂) (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂) (hz₁ : z₁ ≤ z)
    (hz₂ : z ≤ z₂) :
    C r x z + c₁ * q (A₁ r x z) (B₁ r x z) + c₂ * q (A₂ r x z) (B₂ r x z) +
        c₃ * q (A₃ r x z) (B₃ r x z) ≤ 0 := by
  have hr := hr₁.trans hr₂
  have hx := hx₁.trans hx₂
  have hz := hz₁.trans hz₂
  have s1 : ∀ x z, (x = x₁ ∨ x = x₂) → (z = z₁ ∨ z = z₂) →
      C r x z + c₁ * q (A₁ r x z) (B₁ r x z) + c₂ * q (A₂ r x z) (B₂ r x z) +
        c₃ * q (A₃ r x z) (B₃ r x z) ≤ 0 := by
    intro x z h1 h2
    have bx : x₁ ≤ x ∧ x ≤ x₂ := by rcases h1 with rfl | rfl <;> simp [hx]
    have bz : z₁ ≤ z ∧ z ≤ z₂ := by rcases h2 with rfl | rfl <;> simp [hz]
    exact one CK_q CK_q CK_q hc₁ hc₂ hc₃ (aC.fst x z) (a₁.fst x z) (b₁.fst x z) (a₂.fst x z)
      (b₂.fst x z) (a₃.fst x z) (b₃.fst x z) hr₁ hr₂
      (pos _ _ _ le_rfl hr bx.1 bx.2 bz.1 bz.2) (pos _ _ _ hr le_rfl bx.1 bx.2 bz.1 bz.2)
      (vert _ _ _ (.inl rfl) h1 h2) (vert _ _ _ (.inr rfl) h1 h2)
  have s2 : ∀ z, (z = z₁ ∨ z = z₂) →
      C r x z + c₁ * q (A₁ r x z) (B₁ r x z) + c₂ * q (A₂ r x z) (B₂ r x z) +
        c₃ * q (A₃ r x z) (B₃ r x z) ≤ 0 := by
    intro z h2
    have bz : z₁ ≤ z ∧ z ≤ z₂ := by rcases h2 with rfl | rfl <;> simp [hz]
    exact one CK_q CK_q CK_q hc₁ hc₂ hc₃ (aC.snd r z) (a₁.snd r z) (b₁.snd r z) (a₂.snd r z)
      (b₂.snd r z) (a₃.snd r z) (b₃.snd r z) hx₁ hx₂
      (pos _ _ _ hr₁ hr₂ le_rfl hx bz.1 bz.2) (pos _ _ _ hr₁ hr₂ hx le_rfl bz.1 bz.2)
      (s1 _ _ (.inl rfl) h2) (s1 _ _ (.inr rfl) h2)
  exact one CK_q CK_q CK_q hc₁ hc₂ hc₃ (aC.trd r x) (a₁.trd r x) (b₁.trd r x) (a₂.trd r x)
      (b₂.trd r x) (a₃.trd r x) (b₃.trd r x) hz₁ hz₂
      (pos _ _ _ hr₁ hr₂ hx₁ hx₂ le_rfl hz) (pos _ _ _ hr₁ hr₂ hx₁ hx₂ hz le_rfl)
      (s2 _ (.inl rfl)) (s2 _ (.inr rfl))

/-! ## The two prefixes -/

theorem exists_support {l : ℕ → ℝ} (h0 : ∀ i, 0 ≤ l i) (ha : Antitone l) {N : ℕ} (hN : l N = 0) :
    ∃ n ≤ N, l n = 0 ∧ ∀ i, 0 < l i ↔ i < n := by
  classical
  have ex : ∃ n, l n = 0 := ⟨N, hN⟩
  refine ⟨Nat.find ex, Nat.find_min' ex hN, Nat.find_spec ex, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra h'
    have := ha (not_lt.mp h'); rw [Nat.find_spec ex] at this; linarith
  · exact lt_of_le_of_ne (h0 i) (Ne.symm (Nat.find_min ex h))

/-- Splitting off the doubly positive complementary pairs. -/
theorem split {m : ℕ} {l v : ℕ → ℝ} {P : ℝ} (hP : 0 ≤ P) (hl : ∀ i, 0 ≤ l i) (hv : ∀ i, 0 ≤ v i)
    {a b : ℕ} (ha : a ≤ m + 1) (hb : b ≤ m + 1) (la : ∀ i, 0 < l i ↔ i < a)
    (vb : ∀ i, 0 < v i ↔ i < b)
    (pair : ∀ i j, 0 < l i → 0 < v j → i + j = m → l i + v j ≤ P) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m : ℝ) + 1) * P +
      ∑ i ∈ range (min a (m + 1 - b)), (l i - P) + ∑ j ∈ range (min b (m + 1 - a)), (v j - P) := by
  have e1 : ∑ i ∈ range (min a (m + 1 - b)), (l i - P) =
      ∑ i ∈ range (m + 1), if i < min a (m + 1 - b) then l i - P else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp; omega
  have e2 : ∑ i ∈ range (min b (m + 1 - a)), (v i - P) =
      ∑ i ∈ range (m + 1), if i < min b (m + 1 - a) then v i - P else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp; omega
  have e3 : ((m : ℝ) + 1) * P = ∑ i ∈ range (m + 1), P := by simp
  rw [e1, e2, e3, sum_add_distrib, ← sum_range_reflect v,
    ← sum_range_reflect (fun i => if i < min b (m + 1 - a) then v i - P else 0), ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.mp hi
  simp only [show m + 1 - 1 - i = m - i by omega]
  by_cases h1 : i < a <;> by_cases h2 : m - i < b
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith [pair i (m - i) ((la i).mpr h1) ((vb _).mpr h2) (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    have : v (m - i) = 0 := le_antisymm (not_lt.mp (mt (vb _).mp h2)) (hv _)
    linarith
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have : l i = 0 := le_antisymm (not_lt.mp (mt (la _).mp h1)) (hl _)
    linarith
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have : v (m - i) = 0 := le_antisymm (not_lt.mp (mt (vb _).mp h2)) (hv _)
    have : l i = 0 := le_antisymm (not_lt.mp (mt (la _).mp h1)) (hl _)
    linarith

theorem sum_pair (β : ℕ → ℝ) (n : ℕ) : 2 * ∑ i ∈ range n, β (i + 1) =
    ∑ i ∈ range n, (β (i + 1) + β (n - i)) := by
  have : ∑ i ∈ range n, β (n - i) = ∑ i ∈ range n, β (i + 1) := by
    rw [← sum_range_reflect (fun i => β (i + 1)) n]
    exact sum_congr rfl fun i hi => by
      have := mem_range.mp hi; congr 1; omega
  rw [sum_add_distrib, this, two_mul]

/-- The averages `∑_{i≤n} β_i / (n(n+1))` decrease. -/
theorem beta_avg {m : ℕ} {β : ℕ → ℝ} (hadd : ∀ i j, i + j ≤ m → β (i + j) ≤ β i + β j) (n : ℕ)
    (n' : ℕ) (h : n ≤ n') (h' : n' ≤ m) :
    (∑ i ∈ range n', β (i + 1)) * (n * (n + 1)) ≤ (∑ i ∈ range n, β (i + 1)) * (n' * (n' + 1)) := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have ih := ih (by omega)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : (k : ℝ) * β (k + 1) ≤ 2 * ∑ i ∈ range k, β (i + 1) := by
      rw [sum_pair]
      calc (k : ℝ) * β (k + 1) = ∑ i ∈ range k, β (k + 1) := by simp
        _ ≤ _ := sum_le_sum fun i hi => by
          have := mem_range.mp hi
          have := hadd (i + 1) (k - i) (by omega)
          rwa [show i + 1 + (k - i) = k + 1 by omega] at this
    rw [sum_range_succ]
    push_cast
    have hn' : (0 : ℝ) ≤ n * (n + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ hk0
    calc (k : ℝ) * ((∑ i ∈ range k, β (i + 1) + β (k + 1)) * (n * (n + 1)))
        = (k * ∑ i ∈ range k, β (i + 1) + k * β (k + 1)) * (n * (n + 1)) := by ring
      _ ≤ (k * ∑ i ∈ range k, β (i + 1) + 2 * ∑ i ∈ range k, β (i + 1)) * (n * (n + 1)) := by
          gcongr
      _ = ((k : ℝ) + 2) * ((∑ i ∈ range k, β (i + 1)) * (n * (n + 1))) := by ring
      _ ≤ ((k : ℝ) + 2) * ((∑ i ∈ range n, β (i + 1)) * (k * (k + 1))) := by gcongr
      _ = _ := by ring

theorem sum_arith (c : ℝ) (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1) * c = c * (n * (n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Splitting and formula (B) of §7. -/
theorem two_prefixes {m : ℕ} {r W z : ℝ} {Q : Prop} {l v β : ℕ → ℝ}
    (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) {P : ℝ} (hP : 0 ≤ P)
    (pair : ∀ i j, 0 < l i → 0 < v j → i + j = m → l i + v j ≤ P) :
    ∃ (a e : ℕ) (A : ℝ), e ≤ a + 1 ∧ a + 1 ≤ m ∧ (∀ i ≤ a, 0 < l i) ∧ r - 1 ≤ A ∧
      (∀ n ≤ a, ∑ i ∈ range n, ((i : ℝ) + 1) * (z * A) ≤ ∑ i ∈ range n, β (i + 1)) ∧
      (∀ j < e, v j ≤ 1 - r + A - j * (z * A)) ∧
      ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m : ℝ) + 1) * P + ∑ i ∈ range (a + 1), (l i - P) +
        ∑ j ∈ range e, (v j - P) := by
  have hl0 : 0 < l 0 := lt_of_le_of_lt hW h.l0
  obtain ⟨a, ha, -, la⟩ := exists_support h.l_nonneg h.l_anti (h.l_zero (m + 1) le_rfl)
  obtain ⟨b, hb, -, vb⟩ := exists_support h.v_nonneg h.v_anti (h.v_top m (by simp))
  have a0 := (la 0).mp hl0
  have b0 := (vb 0).mp h.v0
  have ba : b ≤ a := by
    by_contra h'
    have h1 := (vb a).mpr (by omega)
    have h2 := (la a).mp (h1.trans_le (h.v_le_l a))
    omega
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz0 : 0 < z := pos_of_mul_pos_left (by rw [hz]; exact one_pos) hm'.le
  have sp := split (m := m) hP h.l_nonneg h.v_nonneg ha (by omega) la vb pair
  obtain ⟨a', ha'⟩ : ∃ a', min a (m + 1 - b) = a' + 1 := ⟨min a (m + 1 - b) - 1, by omega⟩
  have refl : ∀ j, 0 < v j → j + a' + 1 ≤ m →
      ((m - j - 1 : ℕ) : ℝ) * (r - 1 + v j) ≤ 2 * ∑ i ∈ range (m - j - 1), β (i + 1) := by
    intro j hj hja
    rw [sum_pair]
    calc ((m - j - 1 : ℕ) : ℝ) * (r - 1 + v j) = ∑ i ∈ range (m - j - 1), (r - 1 + v j) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => by
        have := mem_range.mp hi
        exact h.beta_reflect _ j _ hj (by simp; omega)
  rw [ha'] at sp
  rcases Nat.eq_zero_or_pos a' with rfl | ha0
  · refine ⟨0, min b (m + 1 - a), r, by omega, by omega, fun i hi => (la i).mpr (by omega),
      by linarith, fun n hn => ?_, fun j hj => ?_, sp⟩
    · obtain rfl : n = 0 := by omega
      simp
    · obtain rfl : j = 0 := by omega
      have := (h.v_le_l 0).trans (h.l_le_one 0)
      push_cast; linarith
  · have ha0' : (0 : ℝ) < a' := by exact_mod_cast ha0
    set s := ∑ i ∈ range a', β (i + 1) with hs
    set A := 2 * s * m / (a' * (a' + 1)) with hA
    have hsA : z * A * (a' * (a' + 1) / 2) = s := by
      rw [hA]; field_simp; linear_combination s * hz
    have bd : ∀ j, 0 < v j → j + a' + 1 ≤ m → v j ≤ 1 - r + A - j * (z * A) := by
      intro j hj hja
      have h1 := refl j hj hja
      have h2 := beta_avg h.beta_add a' (m - j - 1) (by omega) (by simp; omega)
      rw [← hs, ← hsA] at h2
      have hM : ((m - j - 1 : ℕ) : ℝ) = m - j - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have hM0 : (0 : ℝ) < ((m - j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - j - 1)
      generalize (∑ i ∈ range (m - j - 1), β (i + 1)) = s' at h1 h2
      have h3 : s' ≤ z * A * (((m - j - 1 : ℕ) : ℝ) * (((m - j - 1 : ℕ) : ℝ) + 1) / 2) := by
        have hp : (0 : ℝ) < a' * (a' + 1) := by positivity
        refine le_of_mul_le_mul_right ?_ hp
        linarith
      have h4 : r - 1 + v j ≤ z * A * (((m - j - 1 : ℕ) : ℝ) + 1) := by
        refine le_of_mul_le_mul_left ?_ hM0
        linarith
      rw [hM] at h4
      have : z * A * ((m : ℝ) - j - 1 + 1) = A - j * (z * A) := by linear_combination A * hz
      linarith
    refine ⟨a', min b (m + 1 - a), A, by omega, by omega, fun i hi => (la i).mpr (by omega), ?_,
      fun n hn => ?_, fun j hj => bd j ((vb j).mpr (by omega)) (by omega), sp⟩
    · have := bd 0 h.v0 (by omega)
      have := h.v0
      push_cast at *; linarith
    · have h2 := beta_avg h.beta_add n a' hn (by simp; omega)
      rw [sum_arith]
      rw [← hs, ← hsA] at h2
      have hp : (0 : ℝ) < a' * (a' + 1) := by positivity
      refine le_of_mul_le_mul_right ?_ hp
      linarith

/-- The safe prefix for small `A`. -/
theorem second_small {m e : ℕ} {z A r P : ℝ} {v : ℕ → ℝ} (hz : 0 ≤ z) (he : e ≤ m)
    (hv : ∀ j < e, v j ≤ 1 - r + A - j * (z * A)) :
    z * ∑ j ∈ range e, (v j - P) ≤ z * max 0 (1 - r + A - P) + F z m A (1 - r + A - P) := by
  have h1 : ∑ j ∈ range e, (v j - P) ≤
      ∑ j ∈ range (m + 1), max 0 (1 - r + A - P - (j : ℝ) * (z * A)) :=
    (sum_le_sum fun j hj => by
      have := hv j (mem_range.mp hj)
      exact (show v j - P ≤ 1 - r + A - P - (j : ℝ) * (z * A) by linarith).trans
        (le_max_right 0 _)).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left h1 hz).trans (le_of_eq ?_)
  rw [sum_range_succ']; unfold F; push_cast; simp; ring

/-- The safe prefix for intermediate `A`, with the loss caused by the cap `y`. -/
theorem second_mid {m e : ℕ} {z A r P y : ℝ} {v : ℕ → ℝ} (hz : 0 ≤ z) (he : e ≤ m)
    (hv : ∀ j < e, v j ≤ 1 - r + A - j * (z * A)) (hy : ∀ j, v j ≤ y) (hP : P ≤ y) :
    z * ∑ j ∈ range e, (v j - P) ≤
      z * (y - P) + F z m A (1 - r + A - P) - F z m A (1 - r + A - y) := by
  have key : ∀ j : ℕ, 0 ≤ max 0 (1 - r + A - P - ((j : ℝ) + 1) * (z * A)) -
      max 0 (1 - r + A - y - ((j : ℝ) + 1) * (z * A)) := fun j =>
    sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  have h1 : ∑ j ∈ range e, (v j - P) ≤ (y - P) +
      ∑ j ∈ range m, (max 0 (1 - r + A - P - ((j : ℝ) + 1) * (z * A)) -
        max 0 (1 - r + A - y - ((j : ℝ) + 1) * (z * A))) := by
    rcases e with _ | e
    · have := sum_nonneg fun j (_ : j ∈ range m) => key j
      simp only [range_zero, sum_empty]; linarith
    · rw [sum_range_succ', add_comm]
      refine add_le_add (by linarith [hy 0]) ?_
      refine le_trans (sum_le_sum fun j hj => ?_)
        (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : e ≤ m)) fun j _ _ => key j)
      have h1 := hv (j + 1) (by have := mem_range.mp hj; omega)
      push_cast at h1
      rcases le_total (1 - r + A - y - ((j : ℝ) + 1) * (z * A)) 0 with h | h
      · rw [max_eq_left h]
        linarith [le_max_right 0 (1 - r + A - P - ((j : ℝ) + 1) * (z * A))]
      · rw [max_eq_right h]
        linarith [le_max_right 0 (1 - r + A - P - ((j : ℝ) + 1) * (z * A)), hy (j + 1)]
  refine (mul_le_mul_of_nonneg_left h1 hz).trans (le_of_eq ?_)
  rw [sum_sub_distrib]; unfold F; ring

/-- The safe prefix for large `A`: compare with the unsafe one. -/
theorem second_large {e : ℕ} {P x y : ℝ} {l v : ℕ → ℝ} (hvl : ∀ i, v i ≤ l i) (hl : l 0 = x)
    (hy : v 0 ≤ y) (hP : P ≤ y) {a : ℕ} (he : e ≤ a + 1) {z U : ℝ} (hz : 0 ≤ z)
    (hU : ∀ n ≤ a + 1, z * ∑ i ∈ range n, (l i - P) ≤ U) :
    z * ∑ j ∈ range e, (v j - P) ≤ z * (y - x) + U := by
  rcases e with _ | e
  · have := hU 1 (by omega)
    simp [hl] at this ⊢
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hP)]
  · have := hU (e + 1) he
    rw [sum_range_succ'] at this ⊢
    have h2 : ∑ j ∈ range e, (v (j + 1) - P) ≤ ∑ j ∈ range e, (l (j + 1) - P) :=
      sum_le_sum fun j _ => by linarith [hvl (j + 1)]
    have h3 := mul_le_mul_of_nonneg_left h2 hz
    have h4 := mul_le_mul_of_nonneg_left hy hz
    rw [hl] at this
    linarith

/-- The budget line `w₀ + w₁ r` on `[r₁,r₂]`. -/
def Piece (r₁ r₂ w₀ w₁ r W : ℝ) : Prop := r₁ ≤ r ∧ r ≤ r₂ ∧ w₀ + w₁ * r ≤ W


end Erdos361.Paper.Mid
end
