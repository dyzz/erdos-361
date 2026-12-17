module
-- W8EX port: verbatim copy of `CoreJia.ReflectedPrefix` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.PrefixPrice

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Exact reflected-block and head/tail prefix estimates. These finite
inequalities do not assume positivity or monotonicity of the prices. -/
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.ReflectedPrefix
open _root_.CoreJia
open PrefixPrice

/-- Reflecting an actual integer tail preserves its sum exactly. -/
theorem reflected_tail_price (β : ℕ → ℝ) {r k h : ℕ} {c : ℝ}
    (hrk : r < k) (hh : r+k+1=h)
    (hpair : ∀ j, r<j → j≤k → c≤β j+β (h-j)) :
    ((k-r:ℕ):ℝ)*c/2 ≤ prefixSum β k-prefixSum β r := by
  have hpoint (i : ℕ) (hi : i ∈ Finset.range (k-r)) :
      c ≤ β (r+i+1)+β (k-i) := by
    have hin := Finset.mem_range.mp hi
    have he : h-(r+i+1)=k-i := by omega
    simpa only [he] using hpair (r+i+1) (by omega) (by omega)
  have hsum := Finset.sum_le_sum hpoint
  have hreverse : (∑ i ∈ Finset.range (k-r), β (k-i)) =
      ∑ i ∈ Finset.range (k-r), β (r+i+1) := by
    calc
      (∑ i ∈ Finset.range (k-r), β (k-i)) =
          ∑ i ∈ Finset.range (k-r), β (r+((k-r)-1-i)+1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hin := Finset.mem_range.mp hi
        congr 1
        omega
      _ = _ := Finset.sum_range_reflect (fun i => β (r+i+1)) (k-r)
  have hsplit := Finset.sum_range_add (fun i => β (i+1)) r (k-r)
  rw [show r+(k-r)=k by omega] at hsplit
  change prefixSum β k = prefixSum β r+
    ∑ i ∈ Finset.range (k-r), β (r+i+1) at hsplit
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_add_distrib,hreverse] at hsum
  linarith

/-- If each head price pays x and the reflected overlapping tail pays c,
the whole initial deficit is bounded by any capacity at least h-1.
Only pairs for which both indices lie in the actual head are used. -/
theorem reflected_prefix_deficit (β : ℕ → ℝ) {J h : ℕ} {x d c Λ : ℝ}
    (hJh : J<h) (hcapacity : ((h-1:ℕ):ℝ)≤Λ)
    (hprice : ∀ j, 1≤j → j≤J → x≤β j)
    (hpair : ∀ j, 1≤j → j≤J → h-j≤J → c≤β j+β (h-j))
    (hthreshold : c≤d+x) (hroom : 0≤d-c/2) :
    (∑ j ∈ Finset.range J, (d-β (j+1))) ≤ Λ*(d-c/2) := by
  have hlower (n : ℕ) (hn : n≤J) : (n:ℝ)*x≤prefixSum β n := by
    calc
      (n:ℝ)*x = ∑ _j ∈ Finset.range n, x := by simp
      _ ≤ prefixSum β n := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn := Finset.mem_range.mp hj
        exact hprice (j+1) (by omega) (by omega)
  have hdeficit : (∑ j ∈ Finset.range J, (d-β (j+1))) =
      (J:ℝ)*d-prefixSum β J := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,prefixSum]
  rw [hdeficit]
  apply le_trans (b := ((h-1:ℕ):ℝ)*(d-c/2)) ?_
    (mul_le_mul_of_nonneg_right hcapacity hroom)
  let r : ℕ := h-J-1
  have hrh : r+J=h-1 := by dsimp only [r]; omega
  have hhr : r+J+1=h := by dsimp only [r]; omega
  have hrhR : (r:ℝ)+(J:ℝ)=((h-1:ℕ):ℝ) := by exact_mod_cast hrh
  by_cases hJr : J≤r
  · have htwo : 2*(J:ℝ)≤((h-1:ℕ):ℝ) := by
      exact_mod_cast (show 2*J≤h-1 by omega)
    have hroomJ := mul_le_mul_of_nonneg_left hthreshold
      (Nat.cast_nonneg J : (0:ℝ)≤J)
    have hcapacityJ := mul_le_mul_of_nonneg_right htwo hroom
    have hlow := hlower J le_rfl
    nlinarith only [hroomJ,hcapacityJ,hlow]
  · have hrJ : r<J := by omega
    have htail := reflected_tail_price β hrJ hhr (c := c) (by
      intro j hrj hj
      exact hpair j (by omega) hj (by dsimp only [r] at hrj; omega))
    have hlow := hlower r hrJ.le
    have hdiff : ((J-r:ℕ):ℝ)=(J:ℝ)-(r:ℝ) := by
      exact Nat.cast_sub hrJ.le
    have hthresholdR := mul_le_mul_of_nonneg_left hthreshold
      (Nat.cast_nonneg r : (0:ℝ)≤r)
    rw [hdiff] at htail
    rw [← hrhR]
    nlinarith only [htail,hlow,hthresholdR]

end Shortcut.W8EX.CoreJia.ReflectedPrefix

