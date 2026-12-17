module
public import Erdos361.Paper.NumBasic

@[expose] public section


/-!
# §9: the budget line `B₀` and kernels of order 3

* `UpLow d B`: `1/3 ≤ d ≤ 1/2` and `B ≥ B₀(d) = max ((60 d - 11)/144) (d - 1/3)`; every budget
  satisfies it (`upLow_of_env`);
* `UpLow.c1` … `UpLow.c9`: the nine comparisons of `lem:up-checks` (d);
* `UpLow.pi_lt`: `Π(b) < 2B` for `b > 2B`, the last claim of `lem:up-fullfibre` (the bounds by `Π`
  and `Δ` are `Shortcut.W8UP.pair_le` and `triple_le`);
* `order_three`: `lem:up-order3`, for nested families `E_j ⊇ Y_j` of points of a monoid `P`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource)
open CoreJiaR7Counted
open Shortcut.W8UP

namespace Erdos361.Paper

/-! ## The line `B₀` and the comparisons -/

/-- `1/3 ≤ d ≤ 1/2` and `B₀(d) ≤ B`. -/
structure UpLow (d B : ℝ) : Prop where
  d_ge : 1 / 3 ≤ d
  d_le : d ≤ 1 / 2
  left : (60 * d - 11) / 144 ≤ B
  right : d - 1 / 3 ≤ B

theorem upLow_of_env {d B : ℝ} (h1 : 1 / 3 ≤ d) (h2 : d ≤ 1 / 2) (hB : envelope d ≤ B) :
    UpLow d B := by
  have hd : 0 < d := by linarith
  have hr : 0 < 1 / d := by positivity
  obtain ⟨a, b, -⟩ := Num.W_upper (r := 1 / d) (W := 2 * (1 / d * envelope (1 / (1 / d))))
    (by rw [le_div_iff₀ hd]; linarith) (by rw [div_le_iff₀ hd]; linarith) le_rfl
  rw [one_div_one_div] at a b
  have e : d * (1 / d) = 1 := by field_simp
  have a' := mul_le_mul_of_nonneg_left a hd.le
  have b' := mul_le_mul_of_nonneg_left b hd.le
  have e1 : d * (2 * (1 / d * envelope d)) = 2 * envelope d := by field_simp
  rw [e1] at a' b'
  refine ⟨h1, h2, ?_, ?_⟩ <;> nlinarith

/-- `Λ_* = 3d - 1 + max (ε/3) (ε - 1/9)` with `ε = 1 - 2d`. -/
def lamStar (d : ℝ) : ℝ := 3 * d - 1 + max ((1 - 2 * d) / 3) ((1 - 2 * d) - 1 / 9)

namespace UpLow
variable {d B : ℝ} (h : UpLow d B)
include h

theorem d_pos : 0 < d := by linarith [h.d_ge]
theorem B_pos : 0 < B := by linarith [h.d_ge, h.left]
theorem mono {B' : ℝ} (hB : B ≤ B') : UpLow d B' :=
  ⟨h.d_ge, h.d_le, h.left.trans hB, h.right.trans hB⟩

theorem c1 : d < 6 * B := by obtain ⟨_, _, _, _⟩ := h; linarith
theorem c2 : 2 * d - 1 / 2 ≤ 4 * B := by obtain ⟨_, _, _, _⟩ := h; linarith
theorem c3 : 2 * d - 1 / 2 + d ≤ 8 * B := by obtain ⟨_, _, _, _⟩ := h; linarith
theorem c4 : 3 / 2 * d - 1 / 4 ≤ 4 * B := by obtain ⟨_, _, _, _⟩ := h; linarith
theorem c5 : 5 * d - 1 ≤ 12 * B := by obtain ⟨_, _, _, _⟩ := h; linarith
theorem c6 : 2 * d - 1 / 2 + (4 * d - 1) / 3 ≤ 6 * B := by obtain ⟨_, _, _, _⟩ := h; linarith
theorem c7 : 2 * d - 1 / 3 + lamStar d + (lamStar d + (2 * d - 1 / 2)) / 2 ≤ 12 * B := by
  obtain ⟨_, _, _, _⟩ := h
  unfold lamStar
  rcases max_cases ((1 - 2 * d) / 3) ((1 - 2 * d) - 1 / 9) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
    linarith
theorem c8 : 3 * d - 2 / 3 +
    max ((2 * d - 1 / 3) / 2) (((2 * d - 1 / 3) / 2 + 3 * d - 1) / 2) ≤ 9 * B := by
  obtain ⟨_, _, _, _⟩ := h
  rcases max_cases ((2 * d - 1 / 3) / 2) (((2 * d - 1 / 3) / 2 + 3 * d - 1) / 2) with
    ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
theorem c9 : 13 / 3 * d - 17 / 18 ≤ 9 * B := by obtain ⟨_, _, _, _⟩ := h; linarith

/-- `Π(b) < 2B` for `b > 2B`. -/
theorem pi_lt {b : ℝ} (hb : 2 * B < b) : Pi d b < 2 * B := by
  have := h.c2
  have := h.c3
  unfold Pi
  rcases max_cases 0 (d - 2 * b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

end UpLow

/-! ## Order-3 kernels -/

variable {Q : Type*} [AddCommGroup Q] [Fintype Q]

/-- If two families have no points summing to `(1/3, ξ)`, their masses up to `d ≥ 1/3` add up to at
most `2d - 1/3`. -/
theorem third_reflect {X Y : Q → Set ℝ} (hX : ∀ q, MeasurableSet (X q))
    (hY : ∀ q, MeasurableSet (Y q)) {d : ℝ} (hd : 1 / 3 ≤ d) (ξ : Q)
    (hno : ∀ q s t, s ∈ X q → t ∈ Y (ξ - q) → s + t ≠ 1 / 3) :
    prefixMass X d + prefixMass Y d ≤ 2 * d - 1 / 3 := by
  have h := reflect_pair hX hY (by norm_num : (0 : ℝ) ≤ 1 / 3) ξ
    (fun q s t hs ht _ _ hst => hno q s t hs ht hst)
  have s1 := CoreJia.prefixMass_increment X hd
  have s2 := CoreJia.prefixMass_increment Y hd
  linarith

/-- **Order-3 kernels** (`lem:up-order3`).  The masses up to `d` are `(b,x,c)` for `E` and `(u,v,w)`
for `Y`. -/
theorem order_three {P : Q → Set ℝ} (hP : RelSource P) {d B : ℝ} (hL : UpLow d B) {α ξ : Q}
    (hα : α ∈ labels P d) (hb : 2 * B < prefixMass P d) {E Y : ℕ → Q → Set ℝ}
    (hEc : ∀ j q, IsClosed (E j q)) (hYm : ∀ j q, MeasurableSet (Y j q))
    (hEa : ∀ j q, E (j + 1) q ⊆ E j q) (hYa : ∀ j q, Y (j + 1) q ⊆ Y j q)
    (hYE : ∀ j q, Y j q ⊆ E j q) (hEP : ∀ j q, E j q ⊆ P q)
    (hpair : ∀ i j, 2 ≤ i + j → ∀ g h s t, s ∈ E i g → t ∈ Y j h → 1 - (s + t) ∉ P (α - (g + h)))
    (htriple : ∀ g h k s t r, s ∈ Y 0 g → t ∈ E 1 h → r ∈ E 1 k →
      1 - (s + (t + r)) ∉ P (α - (g + (h + k))))
    (hthird : ∀ q s t, s ∈ E 0 q → t ∈ Y 0 (ξ - q) → s + t ≠ 1 / 3)
    {b x c u v w : ℝ} (eb : prefixMass (E 0) d = b) (ex : prefixMass (E 1) d = x)
    (ec : prefixMass (E 2) d = c) (eu : prefixMass (Y 0) d = u) (ev : prefixMass (Y 1) d = v)
    (ew : prefixMass (Y 2) d = w) (hu : 0 < u) (hΘ : 6 * B < b + x + c + u + v + w) :
    2 * B < b ∧ w = 0 ∧ d / 2 < b ∧ c = 0 ∧ b + x + c + u + v + w ≤ 3 * d - 2 / 3 ∧
      b + u ≤ 2 * d - 1 / 3 ∧ b + u + 2 * x ≤ 4 * d - 1 ∧
      (0 < v → b + x + v ≤ 2 * d - 1 / 2) := by
  have hEm : ∀ j q, MeasurableSet (E j q) := fun j q => (hEc j q).measurableSet
  have hd1 := hL.d_ge
  have hd2 := hL.d_le
  have hd0 := hL.d_pos
  have hB0 := hL.B_pos
  have h3 : d < 3 * prefixMass P d := by linarith [hL.c1]
  have hbP : b ≤ prefixMass P d := eb ▸ prefixMass_mono_set (hEP 0) d
  have hxb : x ≤ b := by rw [← eb, ← ex]; exact prefixMass_mono_set (hEa 0) d
  have hcx : c ≤ x := by rw [← ec, ← ex]; exact prefixMass_mono_set (hEa 1) d
  have hvu : v ≤ u := by rw [← eu, ← ev]; exact prefixMass_mono_set (hYa 0) d
  have hwv : w ≤ v := by rw [← ew, ← ev]; exact prefixMass_mono_set (hYa 1) d
  have hub : u ≤ b := by rw [← eu, ← eb]; exact prefixMass_mono_set (hYE 0) d
  have hvx : v ≤ x := by rw [← ev, ← ex]; exact prefixMass_mono_set (hYE 1) d
  have hwc : w ≤ c := by rw [← ew, ← ec]; exact prefixMass_mono_set (hYE 2) d
  have hw0 : 0 ≤ w := ew ▸ CoreJia.prefixMass_nonneg _ _
  -- complementary pairs and the triple
  have hp : ∀ i j, 2 ≤ i + j → 0 < prefixMass (E i) d → 0 < prefixMass (Y j) d →
      prefixMass (E i) d + prefixMass (Y j) d ≤ Pi d (prefixMass P d) := fun i j hij hi hj =>
    pair_le hP hd1 hd2 h3 hα (hEm i) (hYm j) (fun q t ht _ => hEP i q ht)
      (fun q t ht _ => hEP j q (hYE j q ht)) hi hj
      (fun g h s t hs ht _ _ => hpair i j hij g h s t hs ht)
  have hbw := hp 0 2 le_rfl
  have hxv := hp 1 1 le_rfl
  have hcu := hp 2 0 le_rfl
  rw [eb, ew] at hbw
  rw [ex, ev] at hxv
  rw [ec, eu] at hcu
  have ht : 0 < x → u + (x + x) ≤ Tr d (prefixMass P d) := fun hx => by
    have := triple_le hP hd1 hd2 h3 hα (hYm 0) (hEc 1) (hEc 1)
      (fun q t ht _ => hEP 0 q (hYE 0 q ht)) (fun q t ht _ => hEP 1 q ht)
      (fun q t ht _ => hEP 1 q ht) (by rwa [eu]) (by rwa [ex]) (by rwa [ex])
      (fun g h k s t r hs ht hr _ _ _ _ => htriple g h k s t r hs ht hr)
    rwa [eu, ex] at this
  have hlt := hL.pi_lt hb
  have hs : b + u ≤ 2 * d - 1 / 3 := by
    rw [← eb, ← eu]; exact third_reflect (hEm 0) (hYm 0) hd1 ξ hthird
  -- some pair exceeds `2B`, hence `b > 2B` and `w = 0`
  have hb2 : 2 * B < b := by
    by_contra hn
    push Not at hn
    have h1 : b + w ≤ 2 * B := by
      rcases hw0.eq_or_lt with h | h
      · linarith
      · linarith [hbw (by linarith) h]
    have h2 : x + v ≤ 2 * B := by
      rcases (hw0.trans hwv).eq_or_lt with h | h
      · linarith
      · linarith [hxv (by linarith) h]
    have h3 : c + u ≤ 2 * B := by
      rcases (hw0.trans hwc).eq_or_lt with h | h
      · linarith
      · linarith [hcu h hu]
    linarith
  have hw : w = 0 := by
    rcases hw0.eq_or_lt with h | h
    · exact h.symm
    · linarith [hbw (by linarith) h]
  have hPi := Pi_anti d hbP
  have hTr := Tr_anti d hbP
  -- `b > d/2`
  have hbd : d / 2 < b := by
    by_contra hn
    push Not at hn
    rw [Pi_sparse hn] at hPi
    rw [Tr_sparse hn] at hTr
    have c1 := hL.c1
    have c3 := hL.c3
    have c5 := hL.c5
    rcases (hw0.trans hwc).eq_or_lt with hc | hc
    · rcases (hw0.trans hwv).eq_or_lt with hv | hv
      · rcases (hw0.trans (hwc.trans hcx)).eq_or_lt with hx | hx
        · linarith
        · linarith [ht hx]
      · linarith [hxv (by linarith) hv]
    · rcases (hw0.trans hwv).eq_or_lt with hv | hv
      · linarith [hcu hc hu]
      · linarith [hcu hc hu, hxv (by linarith) hv]
  rw [Pi_dense hbd.le] at hPi
  rw [Tr_dense hbd.le] at hTr
  have h2x : b + u + 2 * x ≤ 4 * d - 1 := by
    rcases (hw0.trans (hwc.trans hcx)).eq_or_lt with hx | hx
    · linarith
    · linarith [ht hx]
  have hbxv : 0 < v → b + x + v ≤ 2 * d - 1 / 2 := fun hv => by
    linarith [hxv (by linarith) hv]
  have hc : c = 0 := by
    rcases (hw0.trans hwc).eq_or_lt with hc | hc
    · exact hc.symm
    · exfalso
      have h1 := hcu hc hu
      have c6 := hL.c6
      rcases (hw0.trans hwv).eq_or_lt with hv | hv
      · linarith
      · linarith [hbxv hv]
  refine ⟨hb2, hw, hbd, hc, ?_, hs, h2x, hbxv⟩
  rcases (hw0.trans hwv).eq_or_lt with hv | hv
  · linarith
  · linarith [hbxv hv]

end Erdos361.Paper
end

#print axioms Erdos361.Paper.order_three
