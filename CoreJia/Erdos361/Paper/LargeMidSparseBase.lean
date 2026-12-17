module
public import Erdos361.Paper.LargeMidBase

@[expose] public section


/-!
# Large prime kernels, `3 < r ≤ 7`, sparse case `l 0 ≤ 1/2` (§11)

The two-prefix estimate of `LargeMidBase` with `h = Φ_x(1-x)`, the pair bound `P ≥ (h+1-r/2)₊` and
the chord bound `β_i ≤ 1 + h - L_i/x`.  On every rectangle of the table `h` and `P` are replaced by
affine, resp. bilinear, upper bounds, and the four inequalities (D) are checked at the vertices.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos361.Paper.Mid
open Finset

/-! ## `Φ` -/

/-- The chord of `Φ_x` on `[1-x,1]`. -/
theorem phi_chord {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (hs' : s ≤ x) :
    Phi x (1 - s) ≤ 1 + Phi x (1 - x) - s / x := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / x)
  have hN' : 1 ≤ (N : ℝ) * x := (div_le_iff₀ hx).mp hN
  rw [Num.phi_eq_sum hx (N := N) (by linarith), Num.phi_eq_sum hx (N := N) (by linarith)]
  obtain ⟨t, ht⟩ : ∃ t, t = s / x := ⟨_, rfl⟩
  have e : s = t * x := by rw [ht]; field_simp
  have t0 : 0 ≤ t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht]; exact (div_le_one hx).mpr hs'
  have h1 : ∑ j ∈ range N, max 0 (1 - s - (j : ℝ) * x) ≤
      ∑ j ∈ range N, ((1 - t) * max 0 (1 - (j : ℝ) * x) + t * max 0 (1 - x - (j : ℝ) * x)) := by
    refine sum_le_sum fun j _ => le_trans (le_of_eq ?_) (max_cvx _ _ t t0 t1)
    rw [e]; congr 1; ring
  have h2 : ∑ j ∈ range N, max 0 (1 - (j : ℝ) * x) ≤
      ∑ j ∈ range N, max 0 (1 - x - (j : ℝ) * x) + 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N))
      fun _ _ _ => le_max_left _ _).trans (le_of_eq ?_)
    rw [sum_range_succ']
    congr 1
    · exact sum_congr rfl fun i _ => by congr 1; push_cast; ring
    · simp
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - t)
  rw [← ht]; linarith

theorem phi_quarter {x : ℝ} (h : 1 / 4 ≤ x) (h1 : x ≤ 1 / 3) : Phi x (1 - x) ≤ 3 - 6 * x := by
  obtain ⟨n, a, -, e⟩ := Num.phi_one_exists (by linarith : 0 < x) (by linarith)
  have hn : n ≤ 4 := by
    by_contra h'
    have : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
    nlinarith
  rw [e]
  interval_cases n <;> norm_num <;> linarith

theorem phi_ninth {x : ℝ} (h : 2 / 9 ≤ x) (h1 : x ≤ 1 / 3) : Phi x (1 - x) ≤ 10 / 3 - 7 * x := by
  obtain ⟨n, a, -, e⟩ := Num.phi_one_exists (by linarith : 0 < x) (by linarith)
  have hn : n ≤ 4 := by
    by_contra h'
    have : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
    nlinarith
  rw [e]
  interval_cases n <;> norm_num <;> linarith

/-! ## The prefix estimate -/

theorem first_sparse {m a : ℕ} {z A lam x H P : ℝ} {l β : ℕ → ℝ} (hz : 0 ≤ z) (ham : a ≤ m)
    (hl0 : l 0 = x) (hP : P ≤ x) (hlam : 0 ≤ lam)
    (hl : ∀ i ≤ a, l i ≤ x + lam * (H - β i))
    (gr : ∀ n ≤ a, ∑ i ∈ range n, ((i : ℝ) + 1) * (z * A) ≤ ∑ i ∈ range n, β (i + 1)) :
    ∀ n ≤ a + 1, z * ∑ i ∈ range n, (l i - P) ≤
      z * (x - P) + F z m (lam * A) (x + lam * H - P) := by
  intro n hn
  have e1 := F_nonneg hz m (lam * A) (x + lam * H - P)
  rcases n with _ | n
  · have := mul_nonneg hz (sub_nonneg.mpr hP)
    simp only [range_zero, sum_empty, mul_zero]; linarith
  rw [sum_range_succ', hl0, mul_add, add_comm]
  refine add_le_add le_rfl (le_trans (mul_le_mul_of_nonneg_left ?_ hz)
    (sum_le_F hz ((by omega : n ≤ a).trans ham)))
  calc ∑ i ∈ range n, (l (i + 1) - P)
      ≤ ∑ i ∈ range n, ((x + lam * H - P) - lam * β (i + 1)) := sum_le_sum fun i hi => by
        have := hl (i + 1) (by have := mem_range.mp hi; omega)
        linarith
    _ ≤ ∑ i ∈ range n, ((x + lam * H - P) - lam * (((i : ℝ) + 1) * (z * A))) := by
        have h1 := mul_le_mul_of_nonneg_left (gr n (by omega)) hlam
        rw [mul_sum, mul_sum] at h1
        exact (sum_sub_distrib _ _).le.trans
          ((sub_le_sub_left h1 _).trans (sum_sub_distrib _ _).ge)
    _ ≤ _ := sum_le_sum fun i _ => le_trans (le_of_eq (by ring)) (le_max_right _ _)

def s1 (lam c w r x z H P : ℝ) : ℝ := (2 * (z * (x - P)) - (1 + z) * (w - P)) +
  2 * q (lam * (r + c)) (x + lam * H - P - z * (lam * (r + c)) / 2) + 0 * q 1 0 + 0 * q 1 0

def s2 (lam w r x z H P : ℝ) : ℝ := (z * (x - P) - (1 + z) * (w - P)) +
  1 * q (lam * (r - 1)) (x + lam * H - P - z * (lam * (r - 1)) / 2) + 0 * q 1 0 + 0 * q 1 0

def s3 (lam w r x z H P : ℝ) : ℝ := (2 * (z * (x - P)) - (1 + z) * (w - P)) +
  1 * q (lam * (r - 1 + x)) (x + lam * H - P - z * (lam * (r - 1 + x)) / 2) +
    1 * q (r - 1 + x) (x - P - z * (r - 1 + x) / 2) + 0 * q 1 0

def s4 (lam c t w r x z H P : ℝ) : ℝ := (2 * (z * (x - P)) - (1 + z) * (w - P) +
    ((r + c) * t ^ 2 / 2 - (t - z / 2) * (1 + c - x))) +
  1 * q (lam * (r + c)) (x + lam * H - P - z * (lam * (r + c)) / 2) +
    1 * q (r + c) (1 + c - P - z * (r + c) / 2) + 0 * q 1 0

/-- The four inequalities (D) of §7 in the sparse form of §11. -/
def SQ (lam c t w r x z H P : ℝ) : Prop :=
  s1 lam c w r x z H P ≤ 0 ∧ s2 lam w r x z H P ≤ 0 ∧ s3 lam w r x z H P ≤ 0 ∧
    s4 lam c t w r x z H P ≤ 0

/-- `L/A + b + kA` with `k ≥ 0` is either convex or increasing. -/
theorem hyp_interp {L b k A₀ A A₁ : ℝ} (h0 : 0 < A₀) (h1 : A₀ ≤ A) (h2 : A ≤ A₁) (hk : 0 ≤ k)
    (e0 : L / A₀ + b + k * A₀ ≤ 0) (e1 : L / A₁ + b + k * A₁ ≤ 0) : L / A + b + k * A ≤ 0 := by
  have hA : 0 < A := by linarith
  have hA1 : 0 < A₁ := by linarith
  rcases le_total L 0 with hL | hL
  · have : L / A ≤ L / A₁ := by
      rw [div_le_div_iff₀ hA hA1]; nlinarith
    nlinarith
  · rcases h1.eq_or_lt with rfl | h1'
    · exact e0
    have hd : 0 < A₁ - A₀ := by linarith
    have key : (A₁ - A₀) * (L / A + b + k * A) = (A₁ - A) * (L / A₀ + b + k * A₀) +
        (A - A₀) * (L / A₁ + b + k * A₁) -
        L * ((A₁ - A) * (A - A₀) * (A₁ - A₀)) / (A₀ * A * A₁) := by
      field_simp; ring
    have p1 := mul_nonneg (sub_nonneg.mpr h2) (neg_nonneg.mpr e0)
    have p2 := mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr e1)
    have p3 : 0 ≤ L * ((A₁ - A) * (A - A₀) * (A₁ - A₀)) / (A₀ * A * A₁) := by
      have := sub_nonneg.mpr h2; have := sub_nonneg.mpr h1
      positivity
    by_contra h'
    have := mul_pos hd (not_le.mp h')
    linarith

theorem sparse_of_SQ {m : ℕ} {r W w z lam c t H P : ℝ} {Q : Prop} {l v β : ℕ → ℝ}
    (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) (hm : 0 < m) (hr : 3 < r)
    (hw : w ≤ W) (hH : Phi (l 0) (1 - l 0) ≤ H) (hPH : Phi (l 0) (1 - l 0) + 1 - r / 2 ≤ P)
    (hP0 : 0 ≤ P) (hP : P ≤ l 0) (hlam : 0 < lam) (hlam' : lam ≤ l 0) (hc : 0 ≤ c)
    (D : SQ lam c t w r (l 0) z H P) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz0 : 0 < z := pos_of_mul_pos_left (by rw [hz]; exact one_pos) hm'.le
  have hx1 := h.l_le_one 0
  have hx0 : 0 < l 0 := by linarith
  obtain ⟨a, e, A, hea, ham, la, hA, gr, hv, sp⟩ := two_prefixes h hW hz hP0
    (by
      intro i j hi hj hij
      have := h.word j [i] (by simp) hj (by simpa using hi) (by simp; omega)
      simp at this
      rw [max_eq_left (by linarith)] at this
      linarith)
  have hl : ∀ i ≤ a, l i ≤ l 0 + lam * (H - β i) := by
    intro i hi
    have b1 := (h.beta_le i (la i hi)).trans
      (phi_chord hx0 (la i hi).le (h.l_anti (Nat.zero_le i)))
    have b2 := h.l_anti (Nat.zero_le i)
    rcases le_total 0 (H - β i) with g | g
    · have := mul_nonneg hlam.le g; linarith
    · have b3 : l i / l 0 ≤ 1 + (H - β i) := by linarith
      rw [div_le_iff₀ hx0] at b3
      nlinarith [mul_nonneg (sub_nonneg.mpr hlam') (neg_nonneg.mpr g)]
  have U := first_sparse (z := z) (A := A) (m := m) hz0.le (by omega) rfl hP hlam.le hl gr
  have U1 := U (a + 1) le_rfl
  have hvx : ∀ j, v j ≤ l 0 := fun j => (h.v_anti (Nat.zero_le j)).trans (h.v_le_l 0)
  obtain ⟨D1, D2, D3, D4⟩ := D
  unfold s1 at D1; unfold s2 at D2; unfold s3 at D3; unfold s4 at D4
  have hw' : (1 + z) * w ≤ (1 + z) * W := mul_le_mul_of_nonneg_left hw (by linarith)
  suffices z * ∑ i ∈ range (a + 1), (l i - P) + z * ∑ j ∈ range e, (v j - P) ≤
      (1 + z) * (w - P) by
    have h2 := mul_le_mul_of_nonneg_left sp hz0.le
    refine le_of_mul_le_mul_left (h2.trans ?_) hz0
    push_cast
    have : z * (((m : ℝ) + 1) * W) = (1 + z) * W := by linear_combination W * hz
    have : z * (((m : ℝ) + 1) * P) = (1 + z) * P := by linear_combination P * hz
    linarith
  have fq := fun A (hA : 0 < A) => F_le_q hz0 (mul_pos hlam hA) m (l 0 + lam * H - P)
  rcases le_total (r + c) A with g | g
  · have s := second_large h.v_le_l rfl (h.v_le_l 0) hP hea hz0.le U
    have := F_anti hz0.le m (mul_le_mul_of_nonneg_left g hlam.le) (l 0 + lam * H - P)
    have := fq (r + c) (by linarith)
    linarith
  have aid : Af fun s => s := fun u v s => by ring
  have ac : ∀ c : ℝ, Af fun _ => c := fun c u v s => by ring
  rcases le_total A (r - 1 + l 0) with g' | g'
  · have s := second_small (P := P) hz0.le (by omega : e ≤ m) hv
    have k := one (CK_F hz0.le m) (CK_F hz0.le m) CK_pos (c₁ := 1) (c₂ := 1)
      (c₃ := z) zero_le_one zero_le_one hz0.le
      (C := fun _ => z * (l 0 - P) - (1 + z) * (w - P)) (A₁ := fun A => lam * A)
      (A₂ := fun A => A) (A₃ := fun _ => 1) (B₁ := fun _ => l 0 + lam * H - P)
      (B₂ := fun A => 1 - r + A - P) (B₃ := fun A => 1 - r + A - P)
      (ac _) (fun u v s => by ring) (ac _) aid (fun u v s => by ring) (ac _)
      (fun u v s => by ring) hA g'
      ⟨mul_pos hlam (by linarith), by linarith, one_pos⟩
      ⟨mul_pos hlam (by linarith), by linarith, one_pos⟩
      (by
        rw [F_zero hz0.le m (by linarith) (by linarith : 1 - r + (r - 1) - P ≤ 0),
          max_eq_left (by linarith : 1 - r + (r - 1) - P ≤ 0)]
        have := fq (r - 1) (by linarith)
        linarith)
      (by
        rw [show 1 - r + (r - 1 + l 0) - P = l 0 - P by ring,
          max_eq_right (sub_nonneg.mpr hP)]
        have := fq (r - 1 + l 0) (by linarith)
        have := F_le_q hz0 (by linarith : 0 < r - 1 + l 0) m (l 0 - P)
        linarith)
    linarith
  · have s := second_mid (P := P) hz0.le (by omega : e ≤ m) hv hvx hP
    have hA0 : 0 < A := by linarith
    have f0 := F_ge (w := 1 - r + A - l 0) hz0 hA0 m (by linarith)
      (by
        have : ((m : ℝ) + 1) * (z * A) = A + z * A := by linear_combination A * hz
        have := mul_pos hz0 hA0
        linarith)
    have f1 := fq A hA0
    have f2 := F_le_q hz0 hA0 m (1 - r + A - P)
    -- the common form `L/A + b + kA`
    have form : ∀ A : ℝ, 0 < A →
        ((l 0 + lam * H - P) ^ 2 / (2 * lam) + (r - 1 + P) ^ 2 / 2 - (r - 1 + l 0) ^ 2 / 2) / A +
          (2 * (z * (l 0 - P)) - (1 + z) * (w - P) - z * (l 0 + lam * H - P) / 2 -
            (1 - z / 2) * (r - 1 + P) + (1 - z / 2) * (r - 1 + l 0)) +
          (z ^ 2 * lam / 8 + z ^ 2 / 8) * A =
        2 * (z * (l 0 - P)) - (1 + z) * (w - P) +
          q (lam * A) (l 0 + lam * H - P - z * (lam * A) / 2) +
          q A (1 - r + A - P - z * A / 2) -
          ((1 - r + A - l 0) ^ 2 / (2 * A) - z * (1 - r + A - l 0) / 2) := by
      intro A hA
      unfold q; field_simp; ring
    have key := hyp_interp (A₀ := r - 1 + l 0) (A := A) (A₁ := r + c) (by linarith) g' g
      (by positivity : 0 ≤ z ^ 2 * lam / 8 + z ^ 2 / 8)
      (by
        rw [form _ (by linarith)]
        rw [show 1 - r + (r - 1 + l 0) - l 0 = 0 by ring,
          show 1 - r + (r - 1 + l 0) - P = l 0 - P by ring]
        norm_num
        linarith)
      (by
        rw [form _ (by linarith)]
        rw [show 1 - r + (r + c) - l 0 = 1 + c - l 0 by ring,
          show 1 - r + (r + c) - P = 1 + c - P by ring]
        have hR : 0 < r + c := by linarith
        have : t * (1 + c - l 0) - (r + c) * t ^ 2 / 2 ≤ (1 + c - l 0) ^ 2 / (2 * (r + c)) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (1 + c - l 0 - (r + c) * t)]
        linarith)
    rw [form A hA0] at key
    linarith

/-! ## Vertex checks -/

set_option maxHeartbeats 1000000 in
theorem SQ_box {lam c t w₀ w₁ h₀ h₁ p₀ p₁ p₂ p₃ r₁ r₂ x₁ x₂ z₁ z₂ : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c)
    (hr : 3 ≤ r₁) (hx : 0 ≤ x₁)
    (vert : ∀ r x z, (r = r₁ ∨ r = r₂) → (x = x₁ ∨ x = x₂) → (z = z₁ ∨ z = z₂) →
      SQ lam c t (w₀ + w₁ * r) r x z (h₀ + h₁ * x) (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)))
    {r x z : ℝ} (hr₁ : r₁ ≤ r) (hr₂ : r ≤ r₂) (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂) (hz₁ : z₁ ≤ z)
    (hz₂ : z ≤ z₂) :
    SQ lam c t (w₀ + w₁ * r) r x z (h₀ + h₁ * x) (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact box3 (c₁ := 2) (c₂ := 0) (c₃ := 0) (by norm_num) (by norm_num) (by norm_num)
      (C := fun r x z => 2 * (z * (x - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)))) - (1 + z) * ((w₀ + w₁ * r) - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x))))
      (A₁ := fun r x z => lam * (r + c))
      (B₁ := fun r x z => x + lam * (h₀ + h₁ * x) - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)) - z * (lam * (r + c)) / 2)
      (A₂ := fun r x z => 1)
      (B₂ := fun r x z => 0)
      (A₃ := fun r x z => 1)
      (B₃ := fun r x z => 0)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r x z h1 _ h3 _ _ _ => ⟨mul_pos hlam (by linarith), one_pos, one_pos⟩)
      (fun r x z h1 h2 h3 => (vert r x z h1 h2 h3).1) hr₁ hr₂ hx₁ hx₂ hz₁ hz₂
  · exact box3 (c₁ := 1) (c₂ := 0) (c₃ := 0) (by norm_num) (by norm_num) (by norm_num)
      (C := fun r x z => z * (x - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x))) - (1 + z) * ((w₀ + w₁ * r) - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x))))
      (A₁ := fun r x z => lam * (r - 1))
      (B₁ := fun r x z => x + lam * (h₀ + h₁ * x) - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)) - z * (lam * (r - 1)) / 2)
      (A₂ := fun r x z => 1)
      (B₂ := fun r x z => 0)
      (A₃ := fun r x z => 1)
      (B₃ := fun r x z => 0)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r x z h1 _ h3 _ _ _ => ⟨mul_pos hlam (by linarith), one_pos, one_pos⟩)
      (fun r x z h1 h2 h3 => (vert r x z h1 h2 h3).2.1) hr₁ hr₂ hx₁ hx₂ hz₁ hz₂
  · exact box3 (c₁ := 1) (c₂ := 1) (c₃ := 0) (by norm_num) (by norm_num) (by norm_num)
      (C := fun r x z => 2 * (z * (x - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)))) - (1 + z) * ((w₀ + w₁ * r) - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x))))
      (A₁ := fun r x z => lam * (r - 1 + x))
      (B₁ := fun r x z => x + lam * (h₀ + h₁ * x) - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)) - z * (lam * (r - 1 + x)) / 2)
      (A₂ := fun r x z => r - 1 + x)
      (B₂ := fun r x z => x - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)) - z * (r - 1 + x) / 2)
      (A₃ := fun r x z => 1)
      (B₃ := fun r x z => 0)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r x z h1 _ h3 _ _ _ => ⟨mul_pos hlam (by linarith), by linarith, one_pos⟩)
      (fun r x z h1 h2 h3 => (vert r x z h1 h2 h3).2.2.1) hr₁ hr₂ hx₁ hx₂ hz₁ hz₂
  · exact box3 (c₁ := 1) (c₂ := 1) (c₃ := 0) (by norm_num) (by norm_num) (by norm_num)
      (C := fun r x z => 2 * (z * (x - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)))) - (1 + z) * ((w₀ + w₁ * r) - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x))) + ((r + c) * t ^ 2 / 2 - (t - z / 2) * (1 + c - x)))
      (A₁ := fun r x z => lam * (r + c))
      (B₁ := fun r x z => x + lam * (h₀ + h₁ * x) - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)) - z * (lam * (r + c)) / 2)
      (A₂ := fun r x z => r + c)
      (B₂ := fun r x z => 1 + c - (p₀ + p₁ * r + p₂ * x + p₃ * (r * x)) - z * (r + c) / 2)
      (A₃ := fun r x z => 1)
      (B₃ := fun r x z => 0)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r x z h1 _ h3 _ _ _ => ⟨mul_pos hlam (by linarith), by linarith, one_pos⟩)
      (fun r x z h1 h2 h3 => (vert r x z h1 h2 h3).2.2.2) hr₁ hr₂ hx₁ hx₂ hz₁ hz₂

/-- One rectangle of the table. -/
theorem sparse_rect {r₁ r₂ w₀ w₁ r W : ℝ} (hb : Piece r₁ r₂ w₀ w₁ r W)
    (lam c t h₀ h₁ p₀ p₁ p₂ p₃ x₁ x₂ : ℝ) {m : ℕ} {z : ℝ} {Q : Prop} {l v β : ℕ → ℝ}
    (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) (hm : 10 ≤ m) (hr : 3 < r)
    (hx₁ : x₁ ≤ l 0) (hx₂ : l 0 ≤ x₂) (hr₁ : 3 ≤ r₁) (hlam : 0 < lam) (hlam' : lam ≤ x₁) (hc : 0 ≤ c)
    (hH : Phi (l 0) (1 - l 0) ≤ h₀ + h₁ * l 0)
    (hPH : h₀ + h₁ * l 0 + 1 - r / 2 ≤ p₀ + p₁ * r + p₂ * l 0 + p₃ * (r * l 0))
    (hP0 : 0 ≤ p₀ + p₁ * r + p₂ * l 0 + p₃ * (r * l 0))
    (hP : p₀ + p₁ * r + p₂ * l 0 + p₃ * (r * l 0) ≤ l 0)
    (vert : ∀ r x z, (r = r₁ ∨ r = r₂) → (x = x₁ ∨ x = x₂) → (z = 0 ∨ z = 1 / 10) →
      SQ lam c t (w₀ + w₁ * r) r x z (h₀ + h₁ * x) (p₀ + p₁ * r + p₂ * x + p₃ * (r * x))) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W := by
  have hm' : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hz0 : 0 ≤ z := by
    by_contra h'
    nlinarith
  have hz1 : z ≤ 1 / 10 := by nlinarith
  exact sparse_of_SQ h hW hz (by omega) hr hb.2.2 hH (by linarith) hP0 hP hlam
    (hlam'.trans hx₁) hc
    (SQ_box hlam hc hr₁ (hlam.le.trans hlam') vert hb.1 hb.2.1 hx₁ hx₂ hz0 hz1)

macro "sparse_vertices" : tactic => `(tactic|
  (intro r x z h1 h2 h3
   rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> subst h1 <;>
     subst h2 <;> subst h3 <;> norm_num [SQ, s1, s2, s3, s4, q]))

end Erdos361.Paper.Mid
end
