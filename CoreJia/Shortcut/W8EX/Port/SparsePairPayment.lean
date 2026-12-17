module
-- W8EX port: verbatim copy of `CoreJia.SparsePairPayment` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.ReflectedPrefix

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Complete finite payment for the sparse quarter-to-third window.
Only the active positive head is paired. A reflected self-pair is charged
at half the pair budget, and J=0 and the short-head case are explicit. -/
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.SparsePairPayment
open _root_.CoreJia
open PrefixPrice

theorem reflected_tail_upper (f : ℕ → ℝ) {r J m : ℕ} {C : ℝ}
    (hrJ : r<J) (hm : r+J+1=m)
    (hpair : ∀ j, r<j → j≤J → f j+f (m-j)≤C) :
    prefixSum f J-prefixSum f r≤((J-r:ℕ):ℝ)*C/2 := by
  have hp := ReflectedPrefix.reflected_tail_price (fun j => -f j)
    hrJ hm (c := -C) (by intro j hj hjJ; have := hpair j hj hjJ; linarith)
  have hn (n : ℕ) : prefixSum (fun j => -f j) n= -prefixSum f n := by
    simp only [prefixSum,Finset.sum_neg_distrib]
  rw [hn,hn] at hp
  linarith

/-- The head uses its bottom bound up to k and its ordinary cap afterwards. -/
theorem head_upper (f : ℕ → ℝ) {r k : ℕ} {e u : ℝ}
    (hlow : ∀ j, 1≤j → j≤r → f j≤e)
    (hcap : ∀ j, 1≤j → j≤r → k<j → f j≤u) :
    prefixSum f r≤((min r k:ℕ):ℝ)*e+((r-k:ℕ):ℝ)*u := by
  have hhead (n : ℕ) (hn : n≤r) : prefixSum f n≤(n:ℝ)*e := by
    calc
      prefixSum f n≤∑ _j∈Finset.range n,e := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn := Finset.mem_range.mp hj
        exact hlow (j+1) (by omega) (by omega)
      _ = _ := by simp
  by_cases hrk : r≤k
  · simpa only [min_eq_left hrk,Nat.sub_eq_zero_of_le hrk,Nat.cast_zero,zero_mul,
      add_zero] using hhead r le_rfl
  · have hkr : k≤r := by omega
    have hsplit := Finset.sum_range_add (fun j => f (j+1)) k (r-k)
    rw [show k+(r-k)=r by omega] at hsplit
    change prefixSum f r=prefixSum f k+
      ∑ j∈Finset.range (r-k),f (k+j+1) at hsplit
    have htail : (∑ j∈Finset.range (r-k),f (k+j+1))≤((r-k:ℕ):ℝ)*u := by
      calc
        (∑ j∈Finset.range (r-k),f (k+j+1))≤∑ _j∈Finset.range (r-k),u := by
          apply Finset.sum_le_sum
          intro j hj
          have hjr := Finset.mem_range.mp hj
          exact hcap (k+j+1) (by omega) (by omega) (by omega)
        _ = _ := by simp
    rw [min_eq_right hkr,hsplit]
    linarith [hhead k hkr]

private theorem affine_endpoint_payment {a b N M e u : ℝ}
    (hu : 0≤u) (he0 : 2*u≤e) (he1 : e≤3*u)
    (h2 : 2*a+b+N≤M) (h3 : 3*a+b≤M) :
    a*e+b*u+N*(6*u-2*e)/2≤M*u := by
  by_cases ha : a≤N
  · have he := mul_le_mul_of_nonneg_left he0 (by linarith : 0≤N-a)
    have hm := mul_le_mul_of_nonneg_right h2 hu
    nlinarith only [he,hm]
  · have he := mul_le_mul_of_nonneg_left he1 (by linarith : 0≤a-N)
    have hm := mul_le_mul_of_nonneg_right h3 hu
    nlinarith only [he,hm]

/-- Complete L3 E3(c) finite sequence payment. The high-grade cap is stated
directly as 4j≥m; no ceiling or auxiliary rank cutoff is an input. -/
theorem quarter_third_payment (f : ℕ → ℝ) {m h J : ℕ}
    (hm : m=2*h) (hh : 3≤h) (hJ : J<m) {e u : ℝ}
    (hu : 0≤u) (he0 : 2*u≤e) (he1 : e≤3*u)
    (hlow : ∀ j, 1≤j → j≤J → f j≤e)
    (hcap : ∀ j, 1≤j → j≤J → m≤4*j → f j≤u)
    (hpair : ∀ j, 1≤j → j≤J → m-j≤J → f j+f (m-j)≤6*u-2*e) :
    e+prefixSum f J≤((m+1:ℕ):ℝ)*u := by
  let k : ℕ := (m-1)/4
  have hkh : 2*k+1≤h := by dsimp only [k]; omega
  have hcap' (j : ℕ) (hj : 1≤j) (hjJ : j≤J) (hkj : k<j) : f j≤u :=
    hcap j hj hjJ (by dsimp only [k] at hkj; omega)
  by_cases hshort : J<h
  · have hp := head_upper f hlow hcap'
    have hcoeffN : 3*(1+min J k)+(J-k)≤m+1 := by omega
    have hcoeff : 3*(1+((min J k:ℕ):ℝ))+((J-k:ℕ):ℝ)≤((m+1:ℕ):ℝ) := by
      exact_mod_cast hcoeffN
    have he := mul_le_mul_of_nonneg_left he1
      (show (0:ℝ)≤1+((min J k:ℕ):ℝ) by positivity)
    have hc := mul_le_mul_of_nonneg_right hcoeff hu
    nlinarith only [hp,he,hc]
  · let r : ℕ := m-J-1
    have hrJ : r<J := by dsimp only [r]; omega
    have hrh : r<h := by dsimp only [r]; omega
    have hrm : r+J+1=m := by dsimp only [r]; omega
    have htail := reflected_tail_upper f hrJ hrm (C := 6*u-2*e) (by
      intro j hrj hjJ
      exact hpair j (by omega) hjJ (by omega))
    have hhead := head_upper f (r := r) (k := k)
      (fun j hj hjr => hlow j hj (hjr.trans hrJ.le))
      (fun j hj hjr hkj => hcap' j hj (hjr.trans hrJ.le) hkj)
    have h2N : 2*(1+min r k)+(r-k)+(J-r)≤m+1 := by omega
    have h3N : 3*(1+min r k)+(r-k)≤m+1 := by omega
    have h2 : 2*(1+((min r k:ℕ):ℝ))+((r-k:ℕ):ℝ)+((J-r:ℕ):ℝ)≤
        ((m+1:ℕ):ℝ) := by exact_mod_cast h2N
    have h3 : 3*(1+((min r k:ℕ):ℝ))+((r-k:ℕ):ℝ)≤((m+1:ℕ):ℝ) := by
      exact_mod_cast h3N
    have hp := affine_endpoint_payment hu he0 he1 h2 h3
    nlinarith only [hhead,htail,hp]

end Shortcut.W8EX.CoreJia.SparsePairPayment

