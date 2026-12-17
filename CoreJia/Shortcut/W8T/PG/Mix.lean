module
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Sort
-- W8T: verbatim copy of CoreJia/Shortcut/G62/Mix.lean (only the namespace renamed to Shortcut.W8T.PG), so that
-- W8T does not depend on G62 modules of the removal list.
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ApplyFun
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NthRewrite
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Zify
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section


/-! # G62.15: mixed averaging over two triangles. -/

set_option autoImplicit false
open MeasureTheory intervalIntegral Set

namespace Shortcut.W8T.PG

/-- Average over the triangle with vertices `(0,1,c/2)`, `(1-c/2,0,c)`, `(1,c/2,0)`. -/
theorem triangle_average {c M : ℝ} (hc : 0 < c) (hc2 : c < 2) {F K : ℝ → ℝ}
    (hF : ∀ u v : ℝ, IntervalIntegrable F volume u v)
    (hK : ∀ u v : ℝ, IntervalIntegrable K volume u v)
    (h : ∀ x y z, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → z ∈ Icc 0 c → x+y+z = 1+c/2 →
      F x + F y + K z ≤ M) :
    2 * (∫ t in (0:ℝ)..1, F t) + (1/c) * (∫ t in (0:ℝ)..c, K t) ≤ M := by
  have comp {g : ℝ → ℝ} (hg : ∀ u v : ℝ, IntervalIntegrable g volume u v) {k : ℝ} (hk : k ≠ 0)
      (b : ℝ) : IntervalIntegrable (fun s => g (k*s+b)) volume 0 1 := by
    have h1 := ((hg (0+b) (k+b)).comp_add_right b).comp_mul_left (c := k)
    simpa [hk] using h1
  have val (g : ℝ → ℝ) {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
      (∫ s in (0:ℝ)..1, g (k*s+b)) = k⁻¹ * ∫ t in b..(k+b), g t := by
    rw [intervalIntegral.integral_comp_mul_add g hk b]; simp
  have edge {k₁ b₁ k₂ b₂ k₃ b₃ : ℝ} (h1 : k₁ ≠ 0) (h2 : k₂ ≠ 0) (h3 : k₃ ≠ 0)
      (hh : ∀ s ∈ Icc (0:ℝ) 1, F (k₁*s+b₁) + F (k₂*s+b₂) + K (k₃*s+b₃) ≤ M) :
      k₁⁻¹ * (∫ t in b₁..(k₁+b₁), F t) + k₂⁻¹ * (∫ t in b₂..(k₂+b₂), F t)
        + k₃⁻¹ * (∫ t in b₃..(k₃+b₃), K t) ≤ M := by
    have i1 := comp hF h1 b₁
    have i2 := comp hF h2 b₂
    have i3 := comp hK h3 b₃
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      ((i1.add i2).add i3) (intervalIntegrable_const (c := M)) hh
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      val F h1, val F h2, val K h3] at hm
    simpa using hm
  have hp : (0:ℝ) < 1-c/2 := by linarith
  have e1 := edge (k₁ := 1-c/2) (b₁ := 0) (k₂ := -1) (b₂ := 1) (k₃ := c/2) (b₃ := c/2)
    hp.ne' (by norm_num) (by positivity) (fun s hs => h _ _ _
      ⟨by nlinarith [hs.1], by nlinarith [hs.1,hs.2]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ (by ring))
  have e2 := edge (k₁ := c/2) (b₁ := 1-c/2) (k₂ := c/2) (b₂ := 0) (k₃ := -c) (b₃ := c)
    (by positivity) (by positivity) (by linarith) (fun s hs => h _ _ _
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ ⟨by nlinarith [hs.1], by nlinarith [hs.1,hs.2]⟩
      ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩ (by ring))
  have e3 := edge (k₁ := -1) (b₁ := 1) (k₂ := 1-c/2) (b₂ := c/2) (k₃ := c/2) (b₃ := 0)
    (by norm_num) hp.ne' (by positivity) (fun s hs => h _ _ _
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ (by ring))
  have f1 := integral_add_adjacent_intervals (hF 0 (1-c/2)) (hF (1-c/2) 1)
  have f2 := integral_add_adjacent_intervals (hF 0 (c/2)) (hF (c/2) 1)
  have k1 := integral_add_adjacent_intervals (hK 0 (c/2)) (hK (c/2) c)
  rw [show (1-c/2)+0 = 1-c/2 by ring, show (-1:ℝ)+1 = 0 by ring, show c/2+c/2 = c by ring,
    integral_symm 0 1] at e1
  rw [show c/2+(1-c/2) = 1 by ring, show c/2+0 = c/2 by ring, show -c+c = 0 by ring,
    integral_symm 0 c] at e2
  rw [show (-1:ℝ)+1 = 0 by ring, show (1-c/2)+c/2 = 1 by ring, show c/2+0 = c/2 by ring,
    integral_symm 0 1] at e3
  rw [← f1] at e1 e3 ⊢
  set A := ∫ t in (0:ℝ)..(1-c/2), F t
  set B := ∫ t in (1-c/2)..(1:ℝ), F t
  set C := ∫ t in (0:ℝ)..(c/2), F t
  set D := ∫ t in (c/2)..(1:ℝ), F t
  rw [← k1] at e2 ⊢
  set P := ∫ t in (0:ℝ)..(c/2), K t
  set R := ∫ t in (c/2)..c, K t
  have g1 := mul_le_mul_of_nonneg_left e1 hp.le
  have g2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ c/2)
  have g3 := mul_le_mul_of_nonneg_left e3 hp.le
  have id1 : (1-c/2)*((1-c/2)⁻¹*A + (-1)⁻¹*(-(A+B)) + (c/2)⁻¹*R)
      = A + (1-c/2)*(A+B) + (2/c-1)*R := by field_simp
  have id2 : c/2*((c/2)⁻¹*B + (c/2)⁻¹*C + (-c)⁻¹*(-(P+R))) = B + C + (P+R)/2 := by
    field_simp
  have id3 : (1-c/2)*((-1)⁻¹*(-(A+B)) + (1-c/2)⁻¹*D + (c/2)⁻¹*P)
      = (1-c/2)*(A+B) + D + (2/c-1)*P := by field_simp
  rw [id1] at g1; rw [id2] at g2; rw [id3] at g3
  have key : (2-c/2)*(2*(A+B)+1/c*(P+R)) ≤ (2-c/2)*M := by
    have : (2-c/2)*(1/c*(P+R)) = (2/c-1/2)*(P+R) := by field_simp
    rw [mul_add, this]
    nlinarith
  exact le_of_mul_le_mul_left key (by linarith)

/-- G62.15. -/
theorem mixed_average {l M₃ M₄ : ℝ} (hl : 0 < l) (hl1 : l < 1) {f : ℝ → ℝ}
    (hf : ∀ u v : ℝ, IntervalIntegrable f volume u v)
    (h3 : ∀ x y z, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → z ∈ Icc (0:ℝ) 1 →
      2*(x+y+z) = 3+l → f x + f y + f z ≤ M₃)
    (h4 : ∀ x y z t, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → z ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
      2*(x+y+z+t) = 3+l → f x + f y + f z + f t ≤ M₄) :
    (3+l) * (∫ t in (0:ℝ)..1, f t) ≤ (1-l)*M₃ + l*M₄ := by
  have hp : (0:ℝ) < 1-l := by linarith
  have hq : (0:ℝ) < 1+l := by linarith
  have comp {k : ℝ} (hk : k ≠ 0) (b u v : ℝ) :
      IntervalIntegrable (fun s => f (k*s+b)) volume u v := by
    have h1 := ((hf (k*u+b) (k*v+b)).comp_add_right b).comp_mul_left (c := k)
    simpa [hk] using h1
  have t3 := triangle_average (c := 1-l) (M := M₃) hp (by linarith) hf
    (K := fun z => f (1*z+l)) (comp one_ne_zero l)
    (fun x y z hx hy hz he => h3 x y (1*z+l) hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩
      (by linarith))
  have k1 : (1+l)⁻¹ ≠ 0 := inv_ne_zero hq.ne'
  have k2 : l*(1+l)⁻¹ ≠ 0 := mul_ne_zero hl.ne' k1
  have t4 := triangle_average (c := 1+l) (M := M₄) hq (by linarith) hf
    (K := fun z => f ((1+l)⁻¹*z+0) + f (l*(1+l)⁻¹*z+0))
    (fun u v => (comp k1 0 u v).add (comp k2 0 u v))
    (fun x y z hx hy hz he => by
      have hz0 : 0 ≤ (1+l)⁻¹*z := mul_nonneg (inv_nonneg.mpr hq.le) hz.1
      have hz1 : (1+l)⁻¹*z ≤ 1 := by
        rw [inv_mul_le_iff₀ hq]; linarith [hz.2]
      have hs : (1+l)*((1+l)⁻¹*z) = z := by field_simp
      have := h4 x y ((1+l)⁻¹*z+0) (l*(1+l)⁻¹*z+0) hx hy ⟨by linarith, by linarith⟩
        ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
      linarith)
  rw [intervalIntegral.integral_comp_mul_add f one_ne_zero l] at t3
  rw [intervalIntegral.integral_add (comp k1 0 _ _) (comp k2 0 _ _),
    intervalIntegral.integral_comp_mul_add f k1 0,
    intervalIntegral.integral_comp_mul_add f k2 0] at t4
  simp only [inv_one, one_smul, smul_eq_mul, mul_zero, zero_add, add_zero, one_mul, inv_inv,
    mul_inv] at t3 t4
  rw [show (1+l)⁻¹*(1+l) = 1 by field_simp, show l*(1+l)⁻¹*(1+l) = l by field_simp] at t4
  rw [show 1-l+l = 1 by ring] at t3
  have hadd := integral_add_adjacent_intervals (hf 0 l) (hf l 1)
  set A := ∫ t in (0:ℝ)..l, f t
  set B := ∫ t in l..(1:ℝ), f t
  rw [← hadd] at t3 t4 ⊢
  have g3 := mul_le_mul_of_nonneg_left t3 hp.le
  have g4 := mul_le_mul_of_nonneg_left t4 hl.le
  have i3 : (1-l)*(2*(A+B)+1/(1-l)*B) = (1-l)*2*(A+B)+B := by field_simp
  have i4 : l*(2*(A+B)+1/(1+l)*((1+l)*(A+B)+l⁻¹*(1+l)*A)) = l*2*(A+B)+l*(A+B)+A := by
    field_simp; ring
  rw [i3] at g3; rw [i4] at g4
  nlinarith

end Shortcut.W8T.PG

#print axioms Shortcut.W8T.PG.mixed_average
