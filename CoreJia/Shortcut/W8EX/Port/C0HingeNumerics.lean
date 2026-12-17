module
-- W8EX port: verbatim copy of `CoreJia.C0HingeNumerics` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.TriangleBounds

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Unbounded numerical hinge thresholds for C0.
Every finite hole truncation is covered. Only one middle threshold and
the two-fold threshold are needed; no finite scan in N or q is used. -/
noncomputable section
namespace Shortcut.W8EX.CoreJia.C0HingeNumerics
open _root_.CoreJia
open SmallHoleBudget TriangleBounds

def threshold (N q : ℕ) (d : ℝ) : ℝ :=
  (((N:ℝ)+(q:ℝ))*d-1)/((q:ℝ)*((q:ℝ)+1))

/-- The exact band threshold dominates every quadratic partial sum.
The integer gaps k≤q-1 and q+1≤k retain both reciprocal endpoints. -/
theorem quadratic_threshold {N q : ℕ} (hq : 1 ≤ q) {d e : ℝ}
    (hd : 0 ≤ d) (hNd : 1 ≤ (N:ℝ)*d) (hprev : ((N:ℝ)-1)*d ≤ 1)
    (he : threshold N q d ≤ e) (k : ℕ) :
    (k:ℝ)*d-(k:ℝ)*((k:ℝ)+1)*e/2 ≤ (1-((N:ℝ)-(q:ℝ))*d)/2 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hden : (0:ℝ) < (q:ℝ)*((q:ℝ)+1) := by positivity
  have he' : ((N:ℝ)+(q:ℝ))*d-1 ≤ e*((q:ℝ)*((q:ℝ)+1)) :=
    (div_le_iff₀ hden).mp he
  have hnum : 0 ≤ ((N:ℝ)+(q:ℝ))*d-1 := by
    nlinarith only [hNd,mul_nonneg hq0.le hd]
  let A : ℝ := (((N:ℝ)+(q:ℝ))*(k:ℝ)+((q:ℝ)+1)*((N:ℝ)-(q:ℝ)))*d-
    ((q:ℝ)+(k:ℝ)+1)
  have hp : 0 ≤ ((k:ℝ)-(q:ℝ))*A := by
    by_cases hk : k=q
    · simp only [hk,sub_self,zero_mul,le_refl]
    · by_cases hkq : k < q
      · have hkr : (k:ℝ)+1 ≤ q := by exact_mod_cast hkq
        have h₁ := mul_nonneg (show 0 ≤ (q:ℝ)-1-(k:ℝ) by linarith only [hkr]) hnum
        have h₂ := mul_nonneg (show 0 ≤ 2*(q:ℝ) by positivity)
          (sub_nonneg.mpr hprev)
        have hA : A ≤ 0 := by dsimp only [A]; nlinarith only [h₁,h₂]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hkr]) hA
      · have hkr : (q:ℝ)+1 ≤ k := by exact_mod_cast (show q < k by omega)
        have h₁ := mul_nonneg (show 0 ≤ (k:ℝ)-(q:ℝ)-1 by linarith only [hkr]) hnum
        have h₂ := mul_nonneg (show 0 ≤ 2*((q:ℝ)+1) by positivity)
          (sub_nonneg.mpr hNd)
        have hA : 0 ≤ A := by dsimp only [A]; nlinarith only [h₁,h₂]
        exact mul_nonneg (by linarith only [hkr]) hA
  have hc := mul_nonneg (show 0 ≤ (k:ℝ)*((k:ℝ)+1) by positivity)
    (sub_nonneg.mpr he')
  have ht : 0 ≤ ((q:ℝ)*((q:ℝ)+1))*
      (1-((N:ℝ)-(q:ℝ))*d-2*((k:ℝ)*d-(k:ℝ)*((k:ℝ)+1)*e/2)) := by
    dsimp only [A] at hp
    nlinarith only [hp,hc]
  have hh : 0 ≤ 1-((N:ℝ)-(q:ℝ))*d-
      2*((k:ℝ)*d-(k:ℝ)*((k:ℝ)+1)*e/2) :=
    (mul_nonneg_iff_of_pos_left hden).mp ht
  linarith only [hh]

theorem finite_holes_threshold {N q : ℕ} (hq : 1 ≤ q) {d e : ℝ}
    (hd : 0 ≤ d) (hNd : 1 ≤ (N:ℝ)*d) (hprev : ((N:ℝ)-1)*d ≤ 1)
    (he0 : 0 ≤ e) (he : threshold N q d ≤ e) (n : ℕ) :
    finiteHoleSum d e n ≤ (1-((N:ℝ)-(q:ℝ))*d)/2 := by
  obtain ⟨k,_,hk,_⟩ := exists_positive_cut (d:=d) he0 n
  rw [hk]
  exact quadratic_threshold hq hd hNd hprev he k

theorem inverse_price {N : ℕ} (hN : 0 < N) {u : ℝ}
    (hbase : 1/((N:ℝ)*((N:ℝ)+1)) ≤ u) : 1/(N:ℝ) ≤ ((N:ℝ)+1)*u := by
  exact by have hNr : (0:ℝ) < N := by exact_mod_cast hN
           have hh := (div_le_iff₀ (show (0:ℝ) < (N:ℝ)*((N:ℝ)+1) by positivity)).mp hbase
           apply (div_le_iff₀ hNr).mpr
           nlinarith only [hh]

theorem window_price {N : ℕ} (hN : 0 < N) {d u : ℝ}
    (hbase : 1/((N:ℝ)*((N:ℝ)+1)) ≤ u) (hoff : d-1/(N:ℝ) ≤ u) :
    d ≤ ((N:ℝ)+2)*u := by
  linarith only [inverse_price hN hbase,hoff]

/-- The same two actual ordinary band prices bound each threshold. -/
theorem threshold_price {N q : ℕ} (hN : 0 < N) (hq : 0 < q) {d u : ℝ}
    (hbase : 1/((N:ℝ)*((N:ℝ)+1)) ≤ u) (hoff : d-1/(N:ℝ) ≤ u) :
    threshold N q d ≤ ((N:ℝ)/(q:ℝ)+2/((q:ℝ)+1))*u := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hinv := inverse_price hN hbase
  unfold threshold
  apply (div_le_iff₀ (show (0:ℝ) < (q:ℝ)*((q:ℝ)+1) by positivity)).mpr
  calc
    ((N:ℝ)+(q:ℝ))*d-1 =
        ((N:ℝ)+(q:ℝ))*(d-1/(N:ℝ))+(q:ℝ)*(1/(N:ℝ)) := by
      field_simp
      ring
    _ ≤ ((N:ℝ)+(q:ℝ))*u+(q:ℝ)*(((N:ℝ)+1)*u) :=
      add_le_add (mul_le_mul_of_nonneg_left hoff (by positivity))
        (mul_le_mul_of_nonneg_left hinv hqr.le)
    _ = (((N:ℝ)/(q:ℝ)+2/((q:ℝ)+1))*u)*((q:ℝ)*((q:ℝ)+1)) := by
      field_simp
      ring

/-- For every N≥6 the two-fold empty-layer threshold is reachable
already at twice the actual ordinary price. -/
theorem twofold_reachable {N : ℕ} (hN : 6 ≤ N) {d u : ℝ} (hu : 0 ≤ u)
    (hbase : 1/((N:ℝ)*((N:ℝ)+1)) ≤ u) (hoff : d-1/(N:ℝ) ≤ u) :
    threshold N (N-2) d ≤ 2*u := by
  have hNr : (6:ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (0:ℝ) < (N:ℝ)-2 := by linarith only [hNr]
  have hN1 : (0:ℝ) < (N:ℝ)-1 := by linarith only [hNr]
  have hh := threshold_price (show 0 < N by omega) (show 0 < N-2 by omega) hbase hoff
  have heq : ((N-2:ℕ):ℝ)=(N:ℝ)-2 := by
    rw [Nat.cast_sub (show 2 ≤ N by omega)]
    norm_num
  rw [heq] at hh
  have hc : (N:ℝ)/((N:ℝ)-2)+2/((N:ℝ)-2+1) ≤ 2 := by
    rw [show (N:ℝ)-2+1=(N:ℝ)-1 by ring]
    apply (mul_le_mul_iff_left₀ (show 0 < ((N:ℝ)-2)*((N:ℝ)-1) by positivity)).mp
    field_simp [hN2.ne',hN1.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hNr) hN1.le]
  exact hh.trans (mul_le_mul_of_nonneg_right hc hu)

/-- A single middle threshold controls every low band when N≥7. -/
theorem middle_threshold_price {N q : ℕ} (hN : 0 < N) (hq : 3 ≤ q)
    (hNq : N ≤ 2*q+2) {d u : ℝ} (hu : 0 ≤ u)
    (hbase : 1/((N:ℝ)*((N:ℝ)+1)) ≤ u) (hoff : d-1/(N:ℝ) ≤ u) :
    threshold N q d ≤ (19/6:ℝ)*u := by
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hNr : (N:ℝ) ≤ 2*(q:ℝ)+2 := by exact_mod_cast hNq
  have hc : (N:ℝ)/(q:ℝ)+2/((q:ℝ)+1) ≤ 19/6 := by
    have hq0 : (0:ℝ) < q := by linarith only [hqr]
    apply (mul_le_mul_iff_left₀
      (show (0:ℝ) < 6*(q:ℝ)*((q:ℝ)+1) by positivity)).mp
    field_simp
    have hm := mul_le_mul_of_nonneg_right hNr (show 0 ≤ (q:ℝ)+1 by positivity)
    nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hqr) (show 0 ≤ 7*(q:ℝ)+4 by positivity)]
  exact (threshold_price hN (by omega) hbase hoff).trans
    (mul_le_mul_of_nonneg_right hc hu)

theorem fifth_pair_price {d u : ℝ} (hbase : (1/30:ℝ) ≤ u) (hoff : d-1/5 ≤ u) :
    8*d-1 ≤ 26*u := by
  linarith only [hbase,hoff]

/-- In the remaining fifth band exactly the first three holes can be
positive. The estimate is uniform over every finite natural truncation. -/
theorem fifth_three_holes {d e : ℝ} (he0 : 0 ≤ e)
    (hfour : d ≤ 4*e) (hthree : 3*e ≤ d) (n : ℕ) :
    finiteHoleSum d e n ≤ 3*d-6*e := by
  obtain ⟨k,_,hk,hpos⟩ := exists_positive_cut (d:=d) he0 n
  have hk3 : k ≤ 3 := by
    rcases hpos with rfl | hpos
    · omega
    · by_contra hh
      have hk4 : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
      have hm := mul_le_mul_of_nonneg_right hk4 he0
      linarith only [hfour,hm,hpos]
  rw [hk]
  interval_cases k <;> norm_num <;> linarith only [hthree,he0]

end Shortcut.W8EX.CoreJia.C0HingeNumerics

