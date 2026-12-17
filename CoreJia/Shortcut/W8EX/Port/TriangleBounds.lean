module
-- W8EX port: verbatim copy of `CoreJia.TriangleBounds` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.SmallHoleBudget

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Uniform finite-triangle and convex-endpoint bounds. Every natural
truncation is covered analytically; no numerical grid is used. -/
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.TriangleBounds
open _root_.CoreJia
open SmallHoleBudget

theorem quadratic_partial {d b : ℝ} (hb : 0 < b) (r : ℕ) :
    (r : ℝ)*d-(r : ℝ)*((r : ℝ)+1)*b/2 ≤ (d-b/2)^2/(2*b) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*b)).mpr
  nlinarith only [sq_nonneg (b*(r : ℝ)-d+b/2)]

theorem finite_triangle_quadratic {d b : ℝ} (hb : 0 < b) (n : ℕ) :
    finiteHoleSum d b n ≤ (d-b/2)^2/(2*b) := by
  induction n with
  | zero =>
    simp only [finiteHoleSum,Finset.range_zero,Finset.sum_empty]
    positivity
  | succ n ih =>
    by_cases hlast : d-((n : ℝ)+1)*b ≤ 0
    · simpa only [finiteHoleSum,Finset.sum_range_succ,
        max_eq_left hlast,add_zero] using ih
    · have hall : ∀ i ∈ Finset.range (n+1), 0 ≤ d-((i : ℝ)+1)*b := by
        intro i hi
        have hi' : (i : ℝ) ≤ n := by
          exact_mod_cast (show i ≤ n by have := Finset.mem_range.mp hi; omega)
        have hm := mul_le_mul_of_nonneg_right hi' hb.le
        linarith
      have he : finiteHoleSum d b (n+1) =
          (n+1 : ℕ)*d-(n+1 : ℕ)*((n+1 : ℕ)+1)*b/2 := by
        unfold finiteHoleSum
        rw [Finset.sum_congr rfl (fun i hi => max_eq_right (hall i hi))]
        exact arithmetic_sum d b (n+1)
      rw [he]
      exact quadratic_partial hb (n+1)

theorem scaled_triangle_bound {d T m : ℝ} (hT : 0 < T) (hm : 0 < m) (n : ℕ) :
    finiteHoleSum d (T/m) n ≤ m*d^2/(2*T)-d/2+T/(8*m) := by
  calc
    finiteHoleSum d (T/m) n ≤ (d-(T/m)/2)^2/(2*(T/m)) :=
      finite_triangle_quadratic (div_pos hT hm) n
    _ = _ := by field_simp; ring

/-- A finite untruncated initial sum is always paid by the full positive
part sum, including zero terms at exact reciprocal breakpoints. -/
theorem partial_le_triangle (d b : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    (k : ℝ)*d-(k : ℝ)*((k : ℝ)+1)*b/2 ≤ finiteHoleSum d b n := by
  rw [← arithmetic_sum d b k]
  apply (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range k) => le_max_right 0 _)).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn)
    (fun _ _ _ => le_max_left _ _)

/-- The positive terms of any finite decreasing affine sequence form an
initial segment. The strict endpoint test is retained for exact breakpoints. -/
theorem exists_positive_cut {d b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∃ k ≤ n,
      finiteHoleSum d b n = (k : ℝ)*d-(k : ℝ)*((k : ℝ)+1)*b/2 ∧
      (k = 0 ∨ (k : ℝ)*b < d) := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_,Or.inl rfl⟩
    simp [finiteHoleSum]
  | succ n ih =>
    by_cases hlast : d-((n : ℝ)+1)*b ≤ 0
    · obtain ⟨k,hkn,hk,hpos⟩ := ih
      refine ⟨k,Nat.le_succ_of_le hkn,?_,hpos⟩
      simpa only [finiteHoleSum,Finset.sum_range_succ,
        max_eq_left hlast,add_zero] using hk
    · have hall : ∀ i ∈ Finset.range (n+1), 0 ≤ d-((i : ℝ)+1)*b := by
        intro i hi
        have hi' : (i : ℝ) ≤ n := by
          exact_mod_cast (show i ≤ n by have := Finset.mem_range.mp hi; omega)
        have hm := mul_le_mul_of_nonneg_right hi' hb
        linarith
      refine ⟨n+1,le_rfl,?_,Or.inr ?_⟩
      · unfold finiteHoleSum
        rw [Finset.sum_congr rfl (fun i hi => max_eq_right (hall i hi))]
        exact arithmetic_sum d b (n+1)
      · push_cast
        linarith

theorem max_zero_chord {a b θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    max 0 ((1-θ)*a+θ*b) ≤ (1-θ)*max 0 a+θ*max 0 b := by
  apply max_le
  · exact add_nonneg (mul_nonneg (by linarith) (le_max_left _ _))
      (mul_nonneg hθ (le_max_left _ _))
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right 0 a) (by linarith))
      (mul_le_mul_of_nonneg_left (le_max_right 0 b) hθ)

theorem triangle_chord (d b₀ b₁ : ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (n : ℕ) :
    finiteHoleSum d ((1-θ)*b₀+θ*b₁) n ≤
      (1-θ)*finiteHoleSum d b₀ n+θ*finiteHoleSum d b₁ n := by
  unfold finiteHoleSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show d-((i : ℝ)+1)*((1-θ)*b₀+θ*b₁) =
    (1-θ)*(d-((i : ℝ)+1)*b₀)+θ*(d-((i : ℝ)+1)*b₁) by ring]
  exact max_zero_chord hθ hθ1

theorem affine_frame_endpoints {d c m t x : ℝ}
    (hm : 0 < m) (ht : 0 < t) (hx : 0 ≤ x) (hxt : x ≤ t) (n : ℕ) :
    d-x+finiteHoleSum d ((1-c*x)/m) n ≤
      max (d+finiteHoleSum d (1/m) n)
        (d-t+finiteHoleSum d ((1-c*t)/m) n) := by
  let θ : ℝ := x/t
  have hθ : 0 ≤ θ := div_nonneg hx ht.le
  have hθ1 : θ ≤ 1 := (div_le_one ht).mpr hxt
  have he : (1-c*x)/m = (1-θ)*(1/m)+θ*((1-c*t)/m) := by
    dsimp [θ]
    field_simp
    ring
  have hs := triangle_chord d (1/m) ((1-c*t)/m) hθ hθ1 n
  rw [← he] at hs
  have hxt' : θ*t=x := by dsimp [θ]; field_simp
  have h0 := mul_le_mul_of_nonneg_left
    (le_max_left (d+finiteHoleSum d (1/m) n)
      (d-t+finiteHoleSum d ((1-c*t)/m) n)) (show 0 ≤ 1-θ by linarith)
  have h1 := mul_le_mul_of_nonneg_left
    (le_max_right (d+finiteHoleSum d (1/m) n)
      (d-t+finiteHoleSum d ((1-c*t)/m) n)) hθ
  nlinarith only [hs,hxt',h0,h1]

end Shortcut.W8EX.CoreJia.TriangleBounds

