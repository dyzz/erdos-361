module
-- W8EX port: verbatim copy of `CoreJia.C0FinitePayment` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.SparsePairPayment

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Finite sequence payment for the entire C0 window.
The high-density band uses one exact integer coefficient inequality.
The other bands use fixed ordinary capacities and the unchanged positive
head. No bound on the layer count is introduced. -/
noncomputable section
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.C0FinitePayment
open _root_.CoreJia
open PrefixPrice SparsePairPayment

private theorem head_payment (f : ℕ → ℝ) {m J k : ℕ} {e u c : ℝ}
    (hu : 0 ≤ u) (he : e ≤ c*u)
    (hlow : ∀ j, 1 ≤ j → j ≤ J → f j ≤ e)
    (hcap : ∀ j, 1 ≤ j → j ≤ J → k < j → f j ≤ u)
    (hc : c*(1+((min J k:ℕ):ℝ))+((J-k:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)) :
    e+prefixSum f J ≤ ((m+1:ℕ):ℝ)*u := by
  have hh := head_upper f hlow hcap
  have he' := mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 1+((min J k:ℕ):ℝ) by positivity)
  have hc' := mul_le_mul_of_nonneg_right hc hu
  nlinarith only [hh,he',hc']

/-- Exact high-band coefficient, retaining the first incomplete block.
The equality at m=N+1 is included. -/
theorem high_band_integer {N r m J : ℕ}
    (hN : 4 ≤ N) (hNm : N ≤ m) (hr : N+1 ≤ 2*r) (hJ : r*J < m) :
    (N+2)*(1+min J ((m-1)/N))+2*(J-(m-1)/N) ≤ 2*(m+1) := by
  let k : ℕ := (m-1)/N
  have hNpos : 0 < N := by omega
  have hmpos : 0 < m := by omega
  have hkm : k*N ≤ m-1 := by
    dsimp only [k]
    exact Nat.div_mul_le_self _ _
  have hkm1 : k*N+1 ≤ m := by omega
  have hkmR : (k:ℝ)*(N:ℝ)+1 ≤ m := by exact_mod_cast hkm1
  have hNR : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hmupper : m ≤ (k+1)*N := by
    have hh := (Nat.div_lt_iff_lt_mul hNpos).mp (Nat.lt_succ_self ((m-1)/N))
    change m-1 < (k+1)*N at hh
    omega
  change (N+2)*(1+min J k)+2*(J-k) ≤ 2*(m+1)
  by_cases hk0 : k=0
  · have hmN : m=N := by nlinarith [hmupper]
    have hJ1 : J ≤ 1 := by
      by_contra hh
      have hm := Nat.mul_le_mul_left r (show 2 ≤ J by omega)
      nlinarith [hmN]
    simp only [hk0,min_zero,Nat.sub_zero]
    nlinarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk1
    by_cases hJk : J ≤ k
    · rw [min_eq_left hJk,Nat.sub_eq_zero_of_le hJk]
      have hJR : (J:ℝ) ≤ k := by exact_mod_cast hJk
      have hm := mul_le_mul_of_nonneg_left hJR (show 0 ≤ (N:ℝ)+2 by positivity)
      have hp := mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ (N:ℝ)-2 by linarith)
      have hR : ((N:ℝ)+2)*(1+(J:ℝ))+2*0 ≤ 2*((m:ℝ)+1) := by
        nlinarith only [hm,hp,hkmR]
      exact_mod_cast hR
    · have hkJ : k ≤ J := by omega
      let a : ℕ := m-k*N
      have hka : k*N+a=m := Nat.add_sub_of_le (by omega)
      have ha1 : 1 ≤ a := by dsimp only [a]; omega
      have hr1 : 1 ≤ r := by omega
      have hbound : m ≤ r*(a+2*k-1) := by
        have ha : a+2*k-1=(a-1)+2*k := by omega
        rw [ha,Nat.mul_add]
        have hp := Nat.mul_le_mul_left k hr
        have hq := Nat.mul_le_mul_right (a-1) hr1
        have haa : a-1+1=a := Nat.sub_add_cancel ha1
        nlinarith only [hp,hq,haa,hka,hk1]
      have hJb : J < a+2*k-1 := by
        by_contra hh
        have hmul := Nat.mul_le_mul_left r (le_of_not_gt hh)
        omega
      have hJb' : J+2 ≤ a+2*k := by omega
      have hJR : (J:ℝ)+2 ≤ (a:ℝ)+2*(k:ℝ) := by exact_mod_cast hJb'
      have hkaR : (k:ℝ)*(N:ℝ)+(a:ℝ)=m := by exact_mod_cast hka
      have hp := mul_nonneg (sub_nonneg.mpr hkR) (sub_nonneg.mpr hNR)
      rw [min_eq_right hkJ]
      have hR : ((N:ℝ)+2)*(1+(k:ℝ))+2*((J-k:ℕ):ℝ) ≤ 2*((m:ℝ)+1) := by
        rw [Nat.cast_sub hkJ]
        nlinarith only [hJR,hkaR,hp]
      exact_mod_cast hR

/-- High-band mass payment from an actual r-fold empty-layer cutoff and
the exact N-letter ordinary cap. -/
theorem high_band_payment (f : ℕ → ℝ) {N r m J : ℕ}
    (hN : 4 ≤ N) (hNm : N ≤ m) (hr : N+1 ≤ 2*r) (hJ : r*J < m)
    {e u : ℝ} (hu : 0 ≤ u) (he : 2*e ≤ ((N:ℝ)+2)*u)
    (hlow : ∀ j, 1 ≤ j → j ≤ J → f j ≤ e)
    (hcap : ∀ j, 1 ≤ j → j ≤ J → m ≤ N*j → f j ≤ u) :
    e+prefixSum f J ≤ ((m+1:ℕ):ℝ)*u := by
  have hNpos : 0 < N := by omega
  apply head_payment f hu (show e ≤ (((N:ℝ)+2)/2)*u by linarith) hlow
    (k:=(m-1)/N)
  · intro j hj hjJ hkj
    have hh : m-1 < j*N := (Nat.div_lt_iff_lt_mul hNpos).mp hkj
    exact hcap j hj hjJ (by rw [Nat.mul_comm] at hh; omega)
  · have hc := high_band_integer hN hNm hr hJ
    have hcR : ((N:ℝ)+2)*(1+((min J ((m-1)/N):ℕ):ℝ))+
        2*((J-(m-1)/N:ℕ):ℝ) ≤ 2*((m+1:ℕ):ℝ) := by exact_mod_cast hc
    linarith

theorem seventh_short_payment (f : ℕ → ℝ) {m h J : ℕ}
    (hm : m = 2 * h) (hh : 3 ≤ h) (hJ : J < h) {e u : ℝ}
    (hu : 0 ≤ u) (he : e ≤ (19 / 6 : ℝ) * u)
    (hlow : ∀ j, 1 ≤ j → j ≤ J → f j ≤ e)
    (hcap : ∀ j, 1 ≤ j → j ≤ J → m ≤ 7 * j → f j ≤ u) :
    e+prefixSum f J ≤ ((m+1:ℕ):ℝ)*u := by
  let k : ℕ := (m-1)/7
  apply head_payment f hu he hlow (k:=k)
  · intro j hj hjJ hkj
    exact hcap j hj hjJ (by dsimp only [k] at hkj; omega)
  · have hc : 19*(1+min J k)+6*(J-k) ≤ 6*(m+1) := by dsimp only [k]; omega
    have hcR : (19:ℝ)*(1+((min J k:ℕ):ℝ))+6*((J-k:ℕ):ℝ) ≤
        6*((m+1:ℕ):ℝ) := by exact_mod_cast hc
    linarith

theorem sixth_short_payment (f : ℕ → ℝ) {m h J : ℕ}
    (hm : m = 2 * h) (hh : 3 ≤ h) (hm8 : m ≠ 8) (hJ : J < h) {e u : ℝ}
    (hu : 0 ≤ u) (he : e ≤ (11 / 3 : ℝ) * u)
    (hlow : ∀ j, 1 ≤ j → j ≤ J → f j ≤ e)
    (hcap : ∀ j, 1 ≤ j → j ≤ J → m ≤ 6 * j → f j ≤ u) :
    e+prefixSum f J ≤ ((m+1:ℕ):ℝ)*u := by
  let k : ℕ := (m-1)/6
  apply head_payment f hu he hlow (k:=k)
  · intro j hj hjJ hkj
    exact hcap j hj hjJ (by dsimp only [k] at hkj; omega)
  · have hc : 11*(1+min J k)+3*(J-k) ≤ 3*(m+1) := by dsimp only [k]; omega
    have hcR : (11:ℝ)*(1+((min J k:ℕ):ℝ))+3*((J-k:ℕ):ℝ) ≤
        3*((m+1:ℕ):ℝ) := by exact_mod_cast hc
    linarith

theorem fifth_short_payment (f : ℕ → ℝ) {m h J : ℕ}
    (hm : m = 2 * h) (hh : 4 ≤ h) (hJ : J < h) {e u : ℝ}
    (hu : 0 ≤ u) (he : e ≤ (19 / 6 : ℝ) * u)
    (hlow : ∀ j, 1 ≤ j → j ≤ J → f j ≤ e)
    (hcap : ∀ j, 1 ≤ j → j ≤ J → m ≤ 5 * j → f j ≤ u) :
    e+prefixSum f J ≤ ((m+1:ℕ):ℝ)*u := by
  let k : ℕ := (m-1)/5
  apply head_payment f hu he hlow (k:=k)
  · intro j hj hjJ hkj
    exact hcap j hj hjJ (by dsimp only [k] at hkj; omega)
  · have hc : 19*(1+min J k)+6*(J-k) ≤ 6*(m+1) := by
      by_cases h6 : 6 ≤ h
      · dsimp only [k]; omega
      · have hcases : h=4 ∨ h=5 := by omega
        rcases hcases with rfl | rfl <;> dsimp only [k] <;> omega
    have hcR : (19:ℝ)*(1+((min J k:ℕ):ℝ))+6*((J-k:ℕ):ℝ) ≤
        6*((m+1:ℕ):ℝ) := by exact_mod_cast hc
    linarith

private theorem thin_affine_payment {a b n M e u : ℝ}
    (hu : 0 ≤ u) (he0 : 2*u ≤ e) (he1 : e ≤ (13/6:ℝ)*u)
    (h2 : 2*a+b+n ≤ M) (h13 : 13*a+6*b ≤ 6*M) :
    a*e+b*u+n*(26*u-12*e)/2 ≤ M*u := by
  exact by by_cases ha : a ≤ 6*n
           · have he := mul_le_mul_of_nonneg_left he0 (by linarith : 0 ≤ 6*n-a)
             have hm := mul_le_mul_of_nonneg_right h2 hu
             nlinarith only [he,hm]
           · have he := mul_le_mul_of_nonneg_left he1 (by linarith : 0 ≤ a-6*n)
             have hm := mul_le_mul_of_nonneg_right h13 hu
             nlinarith only [he,hm]

/-- The remaining N=5 region is paid by the same object's bottom mass
and complementary-layer bandwidth. Only the positive head is paired. -/
theorem thin_payment (f : ℕ → ℝ) {m h J : ℕ}
    (hm : m=2*h) (hh : 3 ≤ h) (hJ : J < m) {e u : ℝ}
    (hu : 0 ≤ u) (he0 : 2*u ≤ e) (he1 : e ≤ (13/6:ℝ)*u)
    (hlow : ∀ j, 1 ≤ j → j ≤ J → f j ≤ e)
    (hcap : ∀ j, 1 ≤ j → j ≤ J → m ≤ 5*j → f j ≤ u)
    (hpair : ∀ j, 1 ≤ j → j ≤ J → m-j ≤ J →
      f j+f (m-j) ≤ 26*u-12*e) :
    e+prefixSum f J ≤ ((m+1:ℕ):ℝ)*u := by
  let k : ℕ := (m-1)/5
  have hcap' (j : ℕ) (hj : 1 ≤ j) (hjJ : j ≤ J) (hkj : k < j) : f j ≤ u :=
    hcap j hj hjJ (by dsimp only [k] at hkj; omega)
  by_cases hshort : J < h
  · apply head_payment f hu he1 hlow hcap'
    have hc : 13*(1+min J k)+6*(J-k) ≤ 6*(m+1) := by dsimp only [k]; omega
    have hcR : (13:ℝ)*(1+((min J k:ℕ):ℝ))+6*((J-k:ℕ):ℝ) ≤
        6*((m+1:ℕ):ℝ) := by exact_mod_cast hc
    linarith
  · let r : ℕ := m-J-1
    have hrJ : r < J := by dsimp only [r]; omega
    have hrh : r < h := by dsimp only [r]; omega
    have hrm : r+J+1=m := by dsimp only [r]; omega
    have htail := reflected_tail_upper f hrJ hrm (C:=26*u-12*e) (by
      intro j hrj hjJ
      exact hpair j (by omega) hjJ (by omega))
    have hhead := head_upper f (r:=r) (k:=k)
      (fun j hj hjr => hlow j hj (hjr.trans hrJ.le))
      (fun j hj hjr hkj => hcap' j hj (hjr.trans hrJ.le) hkj)
    have h2N : 2*(1+min r k)+(r-k)+(J-r) ≤ m+1 := by omega
    have h13N : 13*(1+min r k)+6*(r-k) ≤ 6*(m+1) := by dsimp only [k]; omega
    have h2 : 2*(1+((min r k:ℕ):ℝ))+((r-k:ℕ):ℝ)+((J-r:ℕ):ℝ) ≤
        ((m+1:ℕ):ℝ) := by exact_mod_cast h2N
    have h13 : 13*(1+((min r k:ℕ):ℝ))+6*((r-k:ℕ):ℝ) ≤
        6*((m+1:ℕ):ℝ) := by exact_mod_cast h13N
    have hp := thin_affine_payment hu he0 he1 h2 h13
    nlinarith only [hhead,htail,hp]

end Shortcut.W8EX.CoreJia.C0FinitePayment

