module
public import Erdos361.Paper.LargeMidBase

@[expose] public section


/-!
# Dense large-prime bounds for the middle window

Use a three-piece lower bound for the budget in the convex vertex checks.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Mid
open Finset

/-! ## Dense case: the prefix estimate -/

/-- `U(A)` of §7 with `P = 0`, exact sums. -/
def UF (z : ℝ) (m : ℕ) (θ x A : ℝ) : ℝ :=
  z * x + (F z m (θ * A) (x - (1 - θ) * (1 - x)) + F z m A (2 - x)) / 2

theorem UF_anti {z : ℝ} (hz : 0 ≤ z) (m : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) {A A' : ℝ} (h : A ≤ A') :
    UF z m θ x A' ≤ UF z m θ x A := by
  unfold UF
  linarith [F_anti hz m (mul_le_mul_of_nonneg_left h hθ) (x - (1 - θ) * (1 - x)),
    F_anti hz m h (2 - x)]

theorem first_dense {m a : ℕ} {z A θ x : ℝ} {l β : ℕ → ℝ} (hz : 0 ≤ z) (ham : a ≤ m) (hl0 : l 0 = x)
    (hx0 : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : Monotone β)
    (hl : ∀ i ≤ a, 2 * l i ≤ max 0 (x - max (1 - x) (β i)) + (2 - x - max (1 - x) (β i)))
    (gr : ∀ n ≤ a, ∑ i ∈ range n, ((i : ℝ) + 1) * (z * A) ≤ ∑ i ∈ range n, β (i + 1)) :
    ∀ n ≤ a + 1, z * ∑ i ∈ range n, (l i - 0) ≤ UF z m θ x A := by
  intro n hn
  have e1 := F_nonneg hz m (θ * A) (x - (1 - θ) * (1 - x))
  have e2 := F_nonneg hz m A (2 - x)
  rcases n with _ | n
  · simp only [range_zero, sum_empty, mul_zero]; unfold UF; nlinarith [mul_nonneg hz hx0]
  have hn : n ≤ a := by omega
  rw [sum_range_succ', hl0]
  simp only [sub_zero]
  have h1 : 2 * ∑ i ∈ range n, l (i + 1) ≤
      ∑ i ∈ range n, max 0 (x - max (1 - x) (β (i + 1))) +
        ∑ i ∈ range n, (2 - x - max (1 - x) (β (i + 1))) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => hl (i + 1) (by have := mem_range.mp hi; omega)
  have h2 : ∑ i ∈ range n, max 0 (x - max (1 - x) (β (i + 1))) ≤
      ∑ i ∈ range n, max 0 (x - ((1 - θ) * (1 - x) + ((i : ℝ) + 1) * (z * (θ * A)))) := by
    refine prefix_pos (fun i => max (1 - x) (β (i + 1))) _
      (fun i j hij => max_le_max le_rfl (hβ (by omega))) x n fun k hk => ?_
    calc ∑ i ∈ range k, ((1 - θ) * (1 - x) + ((i : ℝ) + 1) * (z * (θ * A)))
        = (1 - θ) * ∑ i ∈ range k, (1 - x) + θ * ∑ i ∈ range k, ((i : ℝ) + 1) * (z * A) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      _ ≤ (1 - θ) * ∑ i ∈ range k, max (1 - x) (β (i + 1)) +
            θ * ∑ i ∈ range k, max (1 - x) (β (i + 1)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left ((gr k (by omega)).trans
              (sum_le_sum fun _ _ => le_max_right _ _)) hθ0)
      _ = _ := by ring
  have h3 : ∑ i ∈ range n, (2 - x - max (1 - x) (β (i + 1))) ≤
      ∑ i ∈ range n, max 0 (2 - x - ((i : ℝ) + 1) * (z * A)) := by
    have : ∑ i ∈ range n, (2 - x - max (1 - x) (β (i + 1))) ≤
        ∑ i ∈ range n, (2 - x - ((i : ℝ) + 1) * (z * A)) := by
      have := (gr n hn).trans (sum_le_sum fun i (_ : i ∈ range n) => le_max_right (1 - x) (β (i + 1)))
      exact (sum_sub_distrib _ _).le.trans ((sub_le_sub_left this _).trans (sum_sub_distrib _ _).ge)
    exact this.trans (sum_le_sum fun _ _ => le_max_right _ _)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) hz
  rw [mul_add] at h4
  have h5 : z * ∑ i ∈ range n, max 0 (x - ((1 - θ) * (1 - x) + ((i : ℝ) + 1) * (z * (θ * A)))) ≤
      F z m (θ * A) (x - (1 - θ) * (1 - x)) := by
    refine le_trans (le_of_eq ?_) (sum_le_F hz (hn.trans ham))
    congr 1; exact sum_congr rfl fun i _ => by congr 1; ring
  have h6 := sum_le_F (A := A) (b := 2 - x) hz (hn.trans ham)
  unfold UF
  linarith

/-- The four inequalities (D) of §7 with `P = 0`, `H = r`, `t = 0`, exact sums. -/
structure DF (z : ℝ) (m : ℕ) (θ r x y Q : ℝ) : Prop where
  d1 : z * (y - x) + 2 * UF z m θ x r ≤ Q
  d2 : UF z m θ x (r - 1) ≤ Q
  d3 : UF z m θ x (r - 1 + y) + z * y + F z m (r - 1 + y) y ≤ Q
  d4 : UF z m θ x r + z * y + F z m r 1 ≤ Q

theorem dense_of_DF {m : ℕ} {r W z θ y : ℝ} {Q : Prop} {l v β : ℕ → ℝ}
    (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) (hm : 0 < m) (hr : 3 < r)
    (hx : 1 / 2 < l 0) (hy : v 0 ≤ y) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (D : DF z m θ r (l 0) y ((1 + z) * W)) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz0 : 0 < z := pos_of_mul_pos_left (by rw [hz]; exact one_pos) hm'.le
  have hx1 := h.l_le_one 0
  have hphi := Num.phi_dense hx.le hx1
  have y0 : 0 ≤ y := (h.v_nonneg 0).trans hy
  obtain ⟨a, e, A, hea, ham, la, hA, gr, hv, sp⟩ := two_prefixes h hW hz (le_refl 0)
    (by
      intro i j hi hj hij
      exfalso
      have := h.word j [i] (by simp) hj (by simpa using hi) (by simp; omega)
      rw [hphi] at this
      simp at this
      rw [max_eq_left (by linarith)] at this
      linarith)
  have hl : ∀ i ≤ a, 2 * l i ≤
      max 0 (l 0 - max (1 - l 0) (β i)) + (2 - l 0 - max (1 - l 0) (β i)) := by
    intro i hi
    have b1 := h.beta_le i (la i hi)
    have b2 := h.l_anti (Nat.zero_le i)
    have b3 := la i hi
    rw [Num.phi_two (by linarith) (by linarith), max_eq_right (by linarith)] at b1
    have b4 := le_max_right 0 (l 0 - max (1 - l 0) (β i))
    have b5 := le_max_left 0 (l 0 - max (1 - l 0) (β i))
    rcases le_total (β i) (1 - l 0) with c | c
    · rw [max_eq_left c] at *; linarith
    · rw [max_eq_right c] at *
      rcases le_total (1 - l i - l 0) 0 with c' | c'
      · rw [max_eq_left c'] at b1; linarith
      · rw [max_eq_right c'] at b1; linarith
  have U := first_dense (z := z) (A := A) (θ := θ) (m := m) hz0.le (by omega) rfl (by linarith)
    hθ0.le hθ1 h.beta_mono hl gr
  have U1 := U (a + 1) le_rfl
  have hvy : ∀ j, v j ≤ y := fun j => (h.v_anti (Nat.zero_le j)).trans hy
  -- it suffices to bound the two prefixes
  suffices z * ∑ i ∈ range (a + 1), (l i - 0) + z * ∑ j ∈ range e, (v j - 0) ≤ (1 + z) * W by
    have h2 := mul_le_mul_of_nonneg_left sp hz0.le
    refine le_of_mul_le_mul_left (h2.trans ?_) hz0
    push_cast
    have : z * (((m : ℝ) + 1) * W) = (1 + z) * W := by linear_combination W * hz
    linarith
  rcases le_total r A with c | c
  · have s := second_large h.v_le_l rfl hy y0 hea hz0.le U
    have := UF_anti hz0.le m hθ0.le (l 0) c
    linarith [D.d1]
  have aθ : Af fun s => θ * s := fun u v s => by ring
  have aid : Af fun s => s := fun u v s => by ring
  have ac : ∀ c : ℝ, Af fun _ => c := fun c u v s => by ring
  rcases le_total A (r - 1 + y) with c' | c'
  · have s := second_small (P := 0) hz0.le (by omega : e ≤ m) hv
    have k := one (CK_F hz0.le m) (CK_F hz0.le m) (CK_F hz0.le m) (c₁ := 1 / 2) (c₂ := 1 / 2)
      (c₃ := 1) (by norm_num) (by norm_num) (by norm_num)
      (C := fun A => z * l 0 - (1 + z) * W + z * (1 - r + A)) (A₁ := fun A => θ * A)
      (A₂ := fun A => A) (A₃ := fun A => A) (B₁ := fun _ => l 0 - (1 - θ) * (1 - l 0))
      (B₂ := fun _ => 2 - l 0) (B₃ := fun A => 1 - r + A)
      (fun u v s => by ring) aθ (ac _) aid (ac _) aid (fun u v s => by ring) hA c'
      ⟨mul_pos hθ0 (by linarith), by linarith, by linarith⟩
      ⟨mul_pos hθ0 (by linarith), by linarith, by linarith⟩
      (by
        have := D.d2
        rw [F_zero hz0.le m (by linarith) (by linarith : 1 - r + (r - 1) ≤ 0)]
        unfold UF at this; linarith)
      (by
        have := D.d3
        rw [show 1 - r + (r - 1 + y) = y by ring]
        unfold UF at this; linarith)
    simp only [sub_zero] at s ⊢
    simp only [sub_zero] at U1
    rw [max_eq_right (by linarith)] at s
    unfold UF at U1
    linarith
  · have s := second_mid (P := 0) hz0.le (by omega : e ≤ m) hv hvy y0
    have f0 := F_nonneg hz0.le m A (1 - r + A - y)
    have k := one (CK_F hz0.le m) (CK_F hz0.le m) (CK_F hz0.le m) (c₁ := 1 / 2) (c₂ := 1 / 2)
      (c₃ := 1) (by norm_num) (by norm_num) (by norm_num)
      (C := fun A => z * l 0 - (1 + z) * W + z * y) (A₁ := fun A => θ * A)
      (A₂ := fun A => A) (A₃ := fun A => A) (B₁ := fun _ => l 0 - (1 - θ) * (1 - l 0))
      (B₂ := fun _ => 2 - l 0) (B₃ := fun A => 1 - r + A)
      (ac _) aθ (ac _) aid (ac _) aid (fun u v s => by ring) c' c
      ⟨mul_pos hθ0 (by linarith), by linarith, by linarith⟩
      ⟨mul_pos hθ0 (by linarith), by linarith, by linarith⟩
      (by
        have := D.d3
        rw [show 1 - r + (r - 1 + y) = y by ring]
        unfold UF at this; linarith)
      (by
        have := D.d4
        rw [show 1 - r + r = 1 by ring]
        unfold UF at this; linarith)
    simp only [sub_zero] at s ⊢
    simp only [sub_zero] at U1
    unfold UF at U1
    linarith

/-! ## Dense case: endpoint checks -/

def d1 (θ w r x y z : ℝ) : ℝ := (z * (x + y) - (1 + z) * w) +
  1 * q (θ * r) (x - (1 - θ) * (1 - x) - z * (θ * r) / 2) + 1 * q r (2 - x - z * r / 2) + 0 * q 1 0

def d2 (θ w r x z : ℝ) : ℝ := (z * x - (1 + z) * w) +
  1 / 2 * q (θ * (r - 1)) (x - (1 - θ) * (1 - x) - z * (θ * (r - 1)) / 2) +
    1 / 2 * q (r - 1) (2 - x - z * (r - 1) / 2) + 0 * q 1 0

def d3 (θ w r x y z : ℝ) : ℝ := (z * (x + y) - (1 + z) * w) +
  1 / 2 * q (θ * (r - 1 + y)) (x - (1 - θ) * (1 - x) - z * (θ * (r - 1 + y)) / 2) +
    1 / 2 * q (r - 1 + y) (2 - x - z * (r - 1 + y) / 2) +
    1 * q (r - 1 + y) (y - z * (r - 1 + y) / 2)

def d4 (θ w r x y z : ℝ) : ℝ := (z * (x + y) - (1 + z) * w) +
  1 / 2 * q (θ * r) (x - (1 - θ) * (1 - x) - z * (θ * r) / 2) +
    1 / 2 * q r (2 - x - z * r / 2) + 1 * q r (1 - z * r / 2)

/-- The four inequalities with real integrals instead of sums. -/
def DQ (θ w r x y z : ℝ) : Prop :=
  d1 θ w r x y z ≤ 0 ∧ d2 θ w r x z ≤ 0 ∧ d3 θ w r x y z ≤ 0 ∧ d4 θ w r x y z ≤ 0

theorem DF_of_DQ {z : ℝ} (hz : 0 < z) (m : ℕ) {θ w W r x y : ℝ} (hθ : 0 < θ) (hr : 3 ≤ r) (hy : 0 ≤ y)
    (hw : w ≤ W) (h : DQ θ w r x y z) : DF z m θ r x y ((1 + z) * W) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold d1 at h1; unfold d2 at h2; unfold d3 at h3; unfold d4 at h4
  have hw' : (1 + z) * w ≤ (1 + z) * W := mul_le_mul_of_nonneg_left hw (by linarith)
  have f1 := fun A (hA : 0 < A) => F_le_q hz (mul_pos hθ hA) m (x - (1 - θ) * (1 - x))
  have f2 := fun A (hA : 0 < A) b => F_le_q hz hA m b
  constructor <;> unfold UF
  · linarith [f1 r (by linarith), f2 r (by linarith) (2 - x)]
  · linarith [f1 (r - 1) (by linarith), f2 (r - 1) (by linarith) (2 - x)]
  · linarith [f1 (r - 1 + y) (by linarith), f2 (r - 1 + y) (by linarith) (2 - x),
      f2 (r - 1 + y) (by linarith) y]
  · linarith [f1 r (by linarith), f2 r (by linarith) (2 - x), f2 r (by linarith) 1]

/-- `x`, `y` are bilinear in `(r,s)`; the inequalities are checked at eight vertices. -/
theorem DQ_box {θ w₀ w₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ r₁ r₂ s₁ s₂ z₁ z₂ : ℝ} (hθ : 0 < θ) (hr : 3 ≤ r₁)
    (hy : ∀ r s, r₁ ≤ r → r ≤ r₂ → s₁ ≤ s → s ≤ s₂ → 0 ≤ b₀ + b₁ * r + b₂ * s + b₃ * (r * s))
    (vert : ∀ r s z, (r = r₁ ∨ r = r₂) → (s = s₁ ∨ s = s₂) → (z = z₁ ∨ z = z₂) →
      DQ θ (w₀ + w₁ * r) r (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)) z)
    {r s z : ℝ} (hr₁ : r₁ ≤ r) (hr₂ : r ≤ r₂) (hs₁ : s₁ ≤ s) (hs₂ : s ≤ s₂) (hz₁ : z₁ ≤ z)
    (hz₂ : z ≤ z₂) :
    DQ θ (w₀ + w₁ * r) r (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)) z := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact box3 zero_le_one zero_le_one le_rfl
      (C := fun r s z => z * ((a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) +
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r _ _ => θ * r) (A₂ := fun r _ _ => r) (A₃ := fun _ _ _ => 1)
      (B₁ := fun r s z => (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        (1 - θ) * (1 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))) - z * (θ * r) / 2)
      (B₂ := fun r s z => 2 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) - z * r / 2)
      (B₃ := fun _ _ _ => 0)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 _ _ _ _ _ => ⟨mul_pos hθ (by linarith), by linarith, one_pos⟩)
      (fun r s z h1 h2 h3 => (vert r s z h1 h2 h3).1) hr₁ hr₂ hs₁ hs₂ hz₁ hz₂
  · exact box3 hh hh le_rfl
      (C := fun r s z => z * (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r _ _ => θ * (r - 1)) (A₂ := fun r _ _ => r - 1) (A₃ := fun _ _ _ => 1)
      (B₁ := fun r s z => (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        (1 - θ) * (1 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))) - z * (θ * (r - 1)) / 2)
      (B₂ := fun r s z => 2 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) - z * (r - 1) / 2)
      (B₃ := fun _ _ _ => 0)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 _ _ _ _ _ => ⟨mul_pos hθ (by linarith), by linarith, one_pos⟩)
      (fun r s z h1 h2 h3 => (vert r s z h1 h2 h3).2.1) hr₁ hr₂ hs₁ hs₂ hz₁ hz₂
  · exact box3 hh hh zero_le_one
      (C := fun r s z => z * ((a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) +
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r s _ => θ * (r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))))
      (A₂ := fun r s _ => r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)))
      (A₃ := fun r s _ => r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)))
      (B₁ := fun r s z => (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        (1 - θ) * (1 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))) -
        z * (θ * (r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)))) / 2)
      (B₂ := fun r s z => 2 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        z * (r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) / 2)
      (B₃ := fun r s z => (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)) -
        z * (r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) / 2)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 h2 h3 h4 _ _ => by
        have := hy r s h1 h2 h3 h4
        exact ⟨mul_pos hθ (by linarith), by linarith, by linarith⟩)
      (fun r s z h1 h2 h3 => (vert r s z h1 h2 h3).2.2.1) hr₁ hr₂ hs₁ hs₂ hz₁ hz₂
  · exact box3 hh hh zero_le_one
      (C := fun r s z => z * ((a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) +
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r _ _ => θ * r) (A₂ := fun r _ _ => r) (A₃ := fun r _ _ => r)
      (B₁ := fun r s z => (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        (1 - θ) * (1 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))) - z * (θ * r) / 2)
      (B₂ := fun r s z => 2 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) - z * r / 2)
      (B₃ := fun r _ z => 1 - z * r / 2)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 _ _ _ _ _ => ⟨mul_pos hθ (by linarith), by linarith, by linarith⟩)
      (fun r s z h1 h2 h3 => (vert r s z h1 h2 h3).2.2.2) hr₁ hr₂ hs₁ hs₂ hz₁ hz₂

/-- Three affine lower bounds suffice. The middle segment joins the
two consecutive minima (220/67, 24/67) and (30/7, 2/7). The last one
goes through (30/7, 2/7) and (21/4, 1/4), and extends to r = 6. -/
def Budget (r W : ℝ) : Prop :=
  Piece 3 (220 / 67) 2 (-1 / 2) r W ∨
  Piece (220 / 67) (30 / 7) (28 / 47) (-17 / 235) r W ∨
  Piece (30 / 7) 6 (4 / 9) (-1 / 27) r W

open Erdos361.W0Contract in
theorem budget {r W : ℝ} (h3 : 3 ≤ r) (h6 : r ≤ 6) (hW : 2 * (r * envelope (1 / r)) ≤ W) :
    Budget r W := by
  have hr : 0 < r := by linarith
  rcases le_total r 4 with h4 | h4
  · obtain ⟨a, b, -⟩ := Num.W_three h3 h4 hW
    rcases le_total r (220 / 67) with h | h
    · exact Or.inl ⟨h3, h, by linarith⟩
    · exact Or.inr (Or.inl ⟨h, by linarith, by linarith⟩)
  rcases le_total r 5 with h5 | h5
  · rcases le_total r (30 / 7) with h | h
    · have a := Num.W_ge_line hr hW 4 (by norm_num) (by norm_num; exact h4) (by norm_num; exact h5)
      norm_num at a
      exact Or.inr (Or.inl ⟨by linarith, h, by linarith⟩)
    · have b := Num.W_ge_band hr hW 4 (by norm_num; exact h5)
      norm_num at b
      exact Or.inr (Or.inr ⟨h, h6, by linarith⟩)
  · have a := Num.W_ge_line hr hW 5 (by norm_num) (by norm_num; exact h5) (by norm_num; exact h6)
    have b := Num.W_ge_band hr hW 5 (by norm_num; exact h6)
    norm_num at a b
    exact Or.inr (Or.inr ⟨by linarith, h6, by linarith⟩)

/-- A fixed coordinate contributes one endpoint, even in a degenerate box. -/
macro "dense_vertices" : tactic => `(tactic|
  (intro r s z h1 h2 h3
   try rw [or_self] at h2
   try rw [or_self] at h3
   rcases h1 with h1 | h1 <;> subst h1 <;>
     (first | subst h2 | (rcases h2 with h2 | h2 <;> subst h2)) <;>
     (first | subst h3 | (rcases h3 with h3 | h3 <;> subst h3)) <;>
     norm_num [DQ, d1, d2, d3, d4, q]))

theorem piece_box {θ w₀ w₁ r₁ r₂ s₁ s₂ z₁ z₂ r s z W : ℝ} (h : Piece r₁ r₂ w₀ w₁ r W)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) (hθ : 0 < θ) (hr : 3 ≤ r₁)
    (hy : ∀ r s, r₁ ≤ r → r ≤ r₂ → s₁ ≤ s → s ≤ s₂ → 0 ≤ b₀ + b₁ * r + b₂ * s + b₃ * (r * s))
    (hs₁ : s₁ ≤ s) (hs₂ : s ≤ s₂) (hz₁ : z₁ ≤ z) (hz₂ : z ≤ z₂) {x y : ℝ}
    (hx : x = a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) (hy' : y = b₀ + b₁ * r + b₂ * s + b₃ * (r * s))
    (vert : ∀ r s z, (r = r₁ ∨ r = r₂) → (s = s₁ ∨ s = s₂) → (z = z₁ ∨ z = z₂) →
      DQ θ (w₀ + w₁ * r) r (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)) z) : ∃ w ≤ W, DQ θ w r x y z := by
  subst hx hy'
  exact ⟨_, h.2.2, DQ_box hθ hr hy vert h.1 h.2.1 hs₁ hs₂ hz₁ hz₂⟩

/-- First row of the table. -/
theorem dense_row1 {r W x z : ℝ} (hb : Budget r W) (hx : 1 / 2 ≤ x) (hx' : x ≤ 3 / 5) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / 10) :
    ∃ w ≤ W, DQ (1 / 3) w r x x z := by
  rcases hb with h | h | h <;>
  · refine piece_box h 0 0 1 0 0 0 1 0 (by norm_num) (by norm_num) (fun r s _ _ _ _ => by linarith)
      hx hx' hz hz' (by ring) (by ring) ?_
    dense_vertices

/-- Second and third rows. -/
theorem dense_row2 {r W x z : ℝ} (hb : Budget r W) (hx : 3 / 5 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / 16) :
    ∃ w ≤ W, DQ 1 w r x x z := by
  rcases hb with h | h | h <;>
  · refine piece_box h 0 0 1 0 0 0 1 0 (by norm_num) (by norm_num) (fun r s _ _ _ _ => by linarith)
      hx hx' hz hz' (by ring) (by ring) ?_
    dense_vertices

/-- Second row alone. -/
theorem dense_left {r W z : ℝ} (hb : Budget r W) (hz : 0 ≤ z) (hz' : z ≤ 1 / 10) :
    ∃ w ≤ W, DQ 1 w r (3 / 5) (3 / 5) z := by
  rcases hb with h | h | h <;>
  · refine piece_box h (3 / 5) 0 0 0 (3 / 5) 0 0 0 (by norm_num) (by norm_num) (fun r s _ _ _ _ => by linarith)
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hz hz' (by ring) (by ring) ?_
    dense_vertices

set_option maxHeartbeats 1000000 in
/-- `p = 11`, `ν ∈ pG`, between the second and the last row. -/
theorem dense_short_left11 {r W s : ℝ} (hb : Budget r W) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ w ≤ W, DQ 1 w r (3 / 5 + s * (2 / 5 - r / 22)) (3 / 5 + s * (2 / 5 - r / 22)) (1 / 10) := by
  rcases hb with h | h | h <;>
  · refine piece_box h (3 / 5) 0 (2 / 5) (-1 / 22) (3 / 5) 0 (2 / 5) (-1 / 22) (by norm_num) (by norm_num) (fun r s _ _ _ _ => by nlinarith)
      hs hs' (le_refl (1 / 10 : ℝ)) (le_refl (1 / 10 : ℝ)) (by ring) (by ring) ?_
    dense_vertices

set_option maxHeartbeats 1000000 in
/-- `p = 11`, `ν ∈ pG`, last row. -/
theorem dense_short_right11 {r W s : ℝ} (hb : Budget r W) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ w ≤ W, DQ 1 w r (1 - s * r / 22) (1 - r / 11 + s * r / 22) (1 / 10) := by
  rcases hb with h | h | h <;>
  · refine piece_box h 1 0 0 (-1 / 22) 1 (-1 / 11) 0 (1 / 22) (by norm_num) (by norm_num) (fun r s _ _ _ _ => by nlinarith)
      hs hs' (le_refl (1 / 10 : ℝ)) (le_refl (1 / 10 : ℝ)) (by ring) (by ring) ?_
    dense_vertices

set_option maxHeartbeats 1000000 in
/-- `p = 13`, `ν ∈ pG`, between the second and the last row. -/
theorem dense_short_left13 {r W s : ℝ} (hb : Budget r W) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ w ≤ W, DQ 1 w r (3 / 5 + s * (2 / 5 - r / 26)) (3 / 5 + s * (2 / 5 - r / 26)) (1 / 12) := by
  rcases hb with h | h | h <;>
  · refine piece_box h (3 / 5) 0 (2 / 5) (-1 / 26) (3 / 5) 0 (2 / 5) (-1 / 26) (by norm_num) (by norm_num) (fun r s _ _ _ _ => by nlinarith)
      hs hs' (le_refl (1 / 12 : ℝ)) (le_refl (1 / 12 : ℝ)) (by ring) (by ring) ?_
    dense_vertices

set_option maxHeartbeats 1000000 in
/-- `p = 13`, `ν ∈ pG`, last row. -/
theorem dense_short_right13 {r W s : ℝ} (hb : Budget r W) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ w ≤ W, DQ 1 w r (1 - s * r / 26) (1 - r / 13 + s * r / 26) (1 / 12) := by
  rcases hb with h | h | h <;>
  · refine piece_box h 1 0 0 (-1 / 26) 1 (-1 / 13) 0 (1 / 26) (by norm_num) (by norm_num) (fun r s _ _ _ _ => by nlinarith)
      hs hs' (le_refl (1 / 12 : ℝ)) (le_refl (1 / 12 : ℝ)) (by ring) (by ring) ?_
    dense_vertices

/-- `x = 1`: the second inequality. -/
theorem dense_right_d2 {r W z : ℝ} (hb : Budget r W) (hz : 0 ≤ z) (hz' : z ≤ 1 / 10) :
    ∃ w ≤ W, d2 1 w r 1 z ≤ 0 := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have key : ∀ r₁ r₂ w₀ w₁ : ℝ, 3 ≤ r₁ → Piece r₁ r₂ w₀ w₁ r W →
      (∀ r s z, (r = r₁ ∨ r = r₂) → (s = (0 : ℝ) ∨ s = 0) → (z = 0 ∨ z = 1 / 10) →
        d2 1 (w₀ + w₁ * r) r 1 z ≤ 0) → ∃ w ≤ W, d2 1 w r 1 z ≤ 0 := by
    intro r₁ r₂ w₀ w₁ h3 h vert
    refine ⟨_, h.2.2, ?_⟩
    exact box3 hh hh le_rfl (C := fun r _ z => z * 1 - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r _ _ => 1 * (r - 1)) (A₂ := fun r _ _ => r - 1) (A₃ := fun _ _ _ => 1)
      (B₁ := fun r _ z => 1 - (1 - 1) * (1 - 1) - z * (1 * (r - 1)) / 2)
      (B₂ := fun r _ z => 2 - 1 - z * (r - 1) / 2) (B₃ := fun _ _ _ => 0)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 _ _ _ _ _ => ⟨by linarith, by linarith, one_pos⟩)
      vert h.1 h.2.1 (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hz hz'
  rcases hb with h | h | h <;>
  · refine key _ _ _ _ (by norm_num) h ?_
    dense_vertices

/-! ## Dense case: conclusion -/

/-- `2 P_p(1/r) r` is the exact sum at `x = y = 1`. -/
theorem stair_eq {m : ℕ} (hm : 0 < m) {z r : ℝ} (hz : z * m = 1) (hr1 : 1 ≤ r) :
    (1 + z) * (2 * (r * Erdos361.Final.stair (m + 1) (1 / r))) = 2 * z + 2 * F z m r 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz' : z = 1 / m := by field_simp; linarith
  have hr : 0 < r := by linarith
  have e : r * ∑ j ∈ range m, max 0 (1 / r - (j : ℝ) / (m : ℕ)) =
      ∑ j ∈ range m, max 0 (1 - (j : ℝ) * (z * r)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, hz']
    congr 1; field_simp
  have e2 : ∑ j ∈ range m, max 0 (1 - (j : ℝ) * (z * r)) =
      1 + ∑ i ∈ range m, max 0 (1 - ((i : ℝ) + 1) * (z * r)) := by
    have h1 := sum_range_succ (fun j : ℕ => max 0 (1 - (j : ℝ) * (z * r))) m
    have h2 := sum_range_succ' (fun j : ℕ => max 0 (1 - (j : ℝ) * (z * r))) m
    have h3 : 1 - (m : ℝ) * (z * r) ≤ 0 := by
      have : (m : ℝ) * (z * r) = r := by linear_combination r * hz
      linarith
    rw [max_eq_left h3] at h1
    push_cast at h2
    rw [zero_mul, sub_zero, max_eq_right (zero_le_one)] at h2
    linarith
  unfold Erdos361.Final.stair F
  rw [Nat.add_sub_cancel, mul_div_assoc', e, e2]
  have e3 : (1 + z) / ((m + 1 : ℕ) : ℝ) = z := by
    push_cast; rw [div_eq_iff (by positivity)]; linear_combination -hz
  calc _ = 2 * ((1 + z) / ((m + 1 : ℕ) : ℝ)) *
        (1 + ∑ i ∈ range m, max 0 (1 - ((i : ℝ) + 1) * (z * r))) := by ring
    _ = _ := by rw [e3]; ring

/-- For `θ = 1`, `y = x` the four inequalities are convex in `x`. -/
theorem DF_interp {m : ℕ} {z r Q x : ℝ} (hz : 0 ≤ z) (hr : 3 ≤ r) (hx : 3 / 5 ≤ x) (hx' : x ≤ 1)
    (D0 : DF z m 1 r (3 / 5) (3 / 5) Q) (D1 : DF z m 1 r 1 1 Q) : DF z m 1 r x x Q := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have k := CK_F hz m
  obtain ⟨a1, a2, a3, a4⟩ := D0
  obtain ⟨b1, b2, b3, b4⟩ := D1
  unfold UF at *
  constructor <;> unfold UF
  · have := one k k k (c₁ := 1) (c₂ := 1) (c₃ := 0) zero_le_one zero_le_one le_rfl (C := fun x => z * (x - x) + 2 * (z * x) - Q)
      (A₁ := fun _ => 1 * r) (A₂ := fun _ => r) (A₃ := fun _ => 1)
      (B₁ := fun x => x - (1 - 1) * (1 - x)) (B₂ := fun x => 2 - x) (B₃ := fun _ => 0)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) hx hx'
      ⟨by linarith, by linarith, one_pos⟩ ⟨by linarith, by linarith, one_pos⟩
      (le_trans (le_of_eq (by ring)) (sub_nonpos.mpr a1))
      (le_trans (le_of_eq (by ring)) (sub_nonpos.mpr b1))
    exact sub_nonpos.mp (le_trans (le_of_eq (by ring)) this)
  · have := one k k k hh hh le_rfl (C := fun x => z * x - Q)
      (A₁ := fun _ => 1 * (r - 1)) (A₂ := fun _ => r - 1) (A₃ := fun _ => 1)
      (B₁ := fun x => x - (1 - 1) * (1 - x)) (B₂ := fun x => 2 - x) (B₃ := fun _ => 0)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) hx hx'
      ⟨by linarith, by linarith, one_pos⟩ ⟨by linarith, by linarith, one_pos⟩
      (by linarith) (by linarith)
    linarith
  · have := one k k k hh hh zero_le_one (C := fun x => z * x + z * x - Q)
      (A₁ := fun x => 1 * (r - 1 + x)) (A₂ := fun x => r - 1 + x) (A₃ := fun x => r - 1 + x)
      (B₁ := fun x => x - (1 - 1) * (1 - x)) (B₂ := fun x => 2 - x) (B₃ := fun x => x)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) hx hx'
      ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
      (by linarith) (by linarith)
    linarith
  · have := one k k k hh hh zero_le_one (C := fun x => z * x + z * x - Q)
      (A₁ := fun _ => 1 * r) (A₂ := fun _ => r) (A₃ := fun _ => r)
      (B₁ := fun x => x - (1 - 1) * (1 - x)) (B₂ := fun x => 2 - x) (B₃ := fun _ => 1)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) hx hx'
      ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
      (by linarith) (by linarith)
    linarith

/-- The right end `x = y = 1` when the prime staircase is paid. -/
theorem DF_right {m : ℕ} {z r W : ℝ} (hm : 0 < m) (hz : z * m = 1) (hz0 : 0 < z)
    (hz' : z ≤ 1 / 10) (hr : 3 ≤ r) (hb : Budget r W)
    (hW : 2 * (r * Erdos361.Final.stair (m + 1) (1 / r)) ≤ W) :
    DF z m 1 r 1 1 ((1 + z) * W) := by
  have s := mul_le_mul_of_nonneg_left hW (by linarith : 0 ≤ 1 + z)
  rw [stair_eq hm hz (by linarith)] at s
  obtain ⟨w, hw, h2⟩ := dense_right_d2 hb hz0.le hz'
  have hw' : (1 + z) * w ≤ (1 + z) * W := mul_le_mul_of_nonneg_left hw (by linarith)
  have e : UF z m 1 1 r = z + F z m r 1 := by unfold UF; norm_num
  have e' : r - 1 + 1 = r := by ring
  constructor
  · rw [e]; linarith
  · unfold d2 at h2; unfold UF
    have f1 := F_le_q hz0 (by linarith : 0 < 1 * (r - 1)) m (1 - (1 - 1) * (1 - 1))
    have f2 := F_le_q hz0 (by linarith : 0 < r - 1) m (2 - 1)
    linarith
  · rw [e', e]; linarith
  · rw [e]; linarith

end Erdos361.Paper.Mid

namespace Erdos361.Paper
open Mid

/-- §11, dense case: `3 < r ≤ 6`, `p ≥ 11`, `l 0 > 1/2`. -/
theorem lowCount_mid_dense : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    LowRows p r W A l v β → 11 ≤ p → r ≤ 6 → 1 / 2 < l 0 →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  intro p r W A l v β h hp hr6 hx
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hr3 := h.lt_r
  have hb := budget hr3.le hr6 h.env
  have hW : 0 ≤ W := by
    have := Num.W_ge_band (by linarith) h.env 5 (by norm_num; exact hr6)
    exact le_trans (by positivity) this
  have hm : 0 < m := by omega
  have hm' : (10 : ℝ) ≤ m := by exact_mod_cast (by omega : 10 ≤ m)
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 1 / m := ⟨_, rfl⟩
  have hzm : z * m = 1 := by rw [hz]; field_simp
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 / 10 := by rw [hz]; exact one_div_le_one_div_of_le (by norm_num) hm'
  have hx1 := h.l_le_one 0
  have hvl := h.v_le_l 0
  have fin := fun (θ y : ℝ) (hy : v 0 ≤ y) (h0 : 0 < θ) (h1 : θ ≤ 1)
    (D : ∃ w ≤ W, DQ θ w r (l 0) y z) =>
    show ∑ i ∈ Finset.range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W by
      obtain ⟨w, hw, D⟩ := D
      exact dense_of_DF h.toRows hW hzm hm hr3 hx hy h0 h1
        (DF_of_DQ hz0 m h0 hr3.le ((h.v_nonneg 0).trans hy) hw D)
  rcases le_total (l 0) (3 / 5) with hx2 | hx2
  · exact fin (1 / 3) (l 0) hvl (by norm_num) (by norm_num) (dense_row1 hb hx.le hx2 hz0.le hz1)
  by_cases hA : A
  · have sh := h.short hA
    by_cases h17 : 17 ≤ m + 1
    · have : z ≤ 1 / 16 := by
        rw [hz]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 16 ≤ m))
      exact fin 1 (l 0) hvl one_pos le_rfl (dense_row2 hb hx2 hx1 hz0.le this)
    have hp' := h.prime
    have : m = 10 ∨ m = 12 := by
      have h1 : m < 16 := by omega
      have h2 : 10 ≤ m := by omega
      interval_cases m <;> first | (left; rfl) | (right; rfl) | (exfalso; revert hp'; norm_num)
    rcases this with rfl | rfl <;> norm_num at sh hz
    · rcases le_total (l 0) (1 - r / 22) with c | c
      · refine fin 1 (l 0) hvl one_pos le_rfl ?_
        have hd : 0 < 2 / 5 - r / 22 := by linarith
        have := dense_short_left11 hb (s := (l 0 - 3 / 5) / (2 / 5 - r / 22))
          (div_nonneg (by linarith) hd.le) ((div_le_one hd).mpr (by linarith))
        rw [div_mul_cancel₀ _ hd.ne'] at this
        rw [hz]; convert this using 4 <;> ring
      · refine fin 1 (2 - r / 11 - l 0) ?_ one_pos le_rfl ?_
        · rcases sh with sh | sh <;> linarith [h.v_nonneg 0]
        have hr0 : 0 < r := by linarith
        have := dense_short_right11 hb (s := (1 - l 0) * 22 / r)
          (div_nonneg (by linarith) hr0.le) ((div_le_one hr0).mpr (by linarith))
        rw [div_mul_cancel₀ _ hr0.ne'] at this
        rw [hz]; convert this using 4 <;> ring
    · rcases le_total (l 0) (1 - r / 26) with c | c
      · refine fin 1 (l 0) hvl one_pos le_rfl ?_
        have hd : 0 < 2 / 5 - r / 26 := by linarith
        have := dense_short_left13 hb (s := (l 0 - 3 / 5) / (2 / 5 - r / 26))
          (div_nonneg (by linarith) hd.le) ((div_le_one hd).mpr (by linarith))
        rw [div_mul_cancel₀ _ hd.ne'] at this
        rw [hz]; convert this using 4 <;> ring
      · refine fin 1 (2 - r / 13 - l 0) ?_ one_pos le_rfl ?_
        · rcases sh with sh | sh <;> linarith [h.v_nonneg 0]
        have hr0 : 0 < r := by linarith
        have := dense_short_right13 hb (s := (1 - l 0) * 26 / r)
          (div_nonneg (by linarith) hr0.le) ((div_le_one hr0).mpr (by linarith))
        rw [div_mul_cancel₀ _ hr0.ne'] at this
        rw [hz]; convert this using 4 <;> ring
  · obtain ⟨w, hw, D⟩ := dense_left hb hz0.le hz1
    exact dense_of_DF h.toRows hW hzm hm hr3 hx hvl one_pos le_rfl
      (DF_interp hz0.le hr3.le hx2 hx1 (DF_of_DQ hz0 m one_pos hr3.le (by norm_num) hw D)
        (DF_right hm hzm hz0 hz1 hr3.le hb (h.active hA)))

end Erdos361.Paper
end
