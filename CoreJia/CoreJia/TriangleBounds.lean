module
public import CoreJia.SmallHoleBudget

@[expose] public section


@[expose] public section


/-! Uniform finite-triangle and convex-endpoint bounds. Every natural
truncation is covered analytically; no numerical grid is used. -/
noncomputable section
open scoped BigOperators
namespace CoreJia.TriangleBounds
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






end CoreJia.TriangleBounds

#print axioms CoreJia.TriangleBounds.finite_triangle_quadratic
#print axioms CoreJia.TriangleBounds.scaled_triangle_bound
