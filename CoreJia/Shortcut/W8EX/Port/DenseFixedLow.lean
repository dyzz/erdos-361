module
-- W8EX port: verbatim copy of `CoreJia.DenseFixedLow` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseBirthPrice
public import Shortcut.W8EX.Port.TriangleBounds

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Exact fixed-layer birth kernels.  The finite triangle is evaluated at
its actual positive cutoff, so reciprocal endpoints retain their zero term.
The final statements concern the unchanged original model and conductor. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DenseFixedLow
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open SmallHoleBudget TriangleBounds DenseBirthPrice

def frameTriangle (m : ℕ) (d : ℝ) : ℝ :=
  d + finiteHoleSum d (1/(m : ℝ)) (m-1)

def halfEndpoint (m : ℕ) (d : ℝ) : ℝ :=
  d/2 + finiteHoleSum d ((1-d)/(m : ℝ)) (m-1)

theorem stair_numerator {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {d : ℝ} (hd : 0 ≤ d) :
    (ℓ : ℝ)*stair ℓ d = frameTriangle (ℓ-1) d := by
  have hne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (show ℓ ≠ 0 by omega)
  have hlen : ℓ-2+1=ℓ-1 := by omega
  have he : (ℓ : ℝ)*stair ℓ d =
      ∑ j ∈ Finset.range (ℓ-1), max 0 (d-(j : ℝ)/(ℓ-1:ℕ)) := by
    unfold stair
    field_simp
  rw [he, ← hlen, Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_div,sub_zero,max_eq_right hd]
  rw [hlen]
  unfold frameTriangle finiteHoleSum
  have hn : ℓ-1-1=ℓ-2 := by omega
  rw [hn,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  push_cast
  ring

/-- The integer cutoff is strict at the last positive term. -/
theorem cut_lt_of_threshold {d b : ℝ} {k r : ℕ}
    (hb : 0 ≤ b) (hr : 0 < r) (hdr : d ≤ (r : ℝ)*b)
    (hcut : k=0 ∨ (k : ℝ)*b<d) : k<r := by
  rcases hcut with rfl | hcut
  · exact hr
  · by_contra hn
    have hrk : (r : ℝ) ≤ k := by exact_mod_cast (show r≤k by omega)
    have hmul := mul_le_mul_of_nonneg_right hrk hb
    linarith

/-- The whole endpoint is paid whenever its effective integer triangle
has k(k+1) at most m.  This includes k=0. -/
theorem half_endpoint_of_small_cut {m k : ℕ} {d : ℝ}
    (hm : 0 < m) (hd : 0 ≤ d) (hkn : k≤m-1)
    (hkk : (k : ℝ)*((k : ℝ)+1) ≤ m)
    (he : finiteHoleSum d ((1-d)/(m : ℝ)) (m-1) =
      (k : ℝ)*d-(k : ℝ)*((k : ℝ)+1)*((1-d)/(m : ℝ))/2) :
    halfEndpoint m d ≤ frameTriangle m d := by
  have hmr : (0 : ℝ)<m := by exact_mod_cast hm
  have hp := partial_le_triangle d (1/(m : ℝ)) hkn
  have hc : (k : ℝ)*((k : ℝ)+1)/(2*(m : ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<2*(m : ℝ))).mpr
    nlinarith only [hkk]
  have hgap : d*((k : ℝ)*((k : ℝ)+1)/(2*(m : ℝ))-1/2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr hc)
  unfold halfEndpoint frameTriangle
  rw [he]
  calc
    d/2+((k : ℝ)*d-(k : ℝ)*((k : ℝ)+1)*((1-d)/(m : ℝ))/2) =
        d+((k : ℝ)*d-(k : ℝ)*((k : ℝ)+1)*(1/(m : ℝ))/2)+
          d*((k : ℝ)*((k : ℝ)+1)/(2*(m : ℝ))-1/2) := by ring
    _ ≤ d+finiteHoleSum d (1/(m : ℝ)) (m-1) := by linarith

theorem endpoint_six {d : ℝ} (hd : 0 ≤ d) (hwindow : d ≤ 1 / 3) :
    halfEndpoint 6 d ≤ frameTriangle 6 d := by
  have hb : 0 ≤ (1-d)/6 := by linarith
  obtain ⟨k,hkn,he,hcut⟩ := exists_positive_cut (d:=d) hb 5
  have hk : k<3 := cut_lt_of_threshold hb (by omega)
    (by norm_num; linarith) hcut
  have hkk : (k : ℝ)*((k : ℝ)+1)≤6 := by interval_cases k <;> norm_num
  exact half_endpoint_of_small_cut (by omega) hd hkn hkk he

theorem endpoint_twelve {d : ℝ} (hd : 0 ≤ d) (hwindow : d ≤ 1 / 4) :
    halfEndpoint 12 d ≤ frameTriangle 12 d := by
  have hb : 0 ≤ (1-d)/12 := by linarith
  obtain ⟨k,hkn,he,hcut⟩ := exists_positive_cut (d:=d) hb 11
  have hk : k<4 := cut_lt_of_threshold hb (by omega)
    (by norm_num; linarith) hcut
  have hkk : (k : ℝ)*((k : ℝ)+1)≤12 := by interval_cases k <;> norm_num
  exact half_endpoint_of_small_cut (by omega) hd hkn hkk he

theorem endpoint_sixteen {d : ℝ} (hd : 0 ≤ d) (hwindow : d ≤ 1 / 5) :
    halfEndpoint 16 d ≤ frameTriangle 16 d := by
  have hb : 0 ≤ (1-d)/16 := by linarith
  obtain ⟨k,hkn,he,hcut⟩ := exists_positive_cut (d:=d) hb 15
  have hk : k<4 := cut_lt_of_threshold hb (by omega)
    (by norm_num; linarith) hcut
  have hkk : (k : ℝ)*((k : ℝ)+1)≤16 := by interval_cases k <;> norm_num
  exact half_endpoint_of_small_cut (by omega) hd hkn hkk he

/-- For m=10 the only extra cutoff is k=3; its entire real interval is
paid by the first three untruncated terms of the original stair. -/
theorem endpoint_ten {d : ℝ} (hd : 0 ≤ d) (hwindow : d≤1/4) :
    halfEndpoint 10 d ≤ frameTriangle 10 d := by
  have hb : 0 ≤ (1-d)/10 := by linarith
  obtain ⟨k,hkn,he,hcut⟩ := exists_positive_cut (d:=d) hb 9
  have hk : k<4 := cut_lt_of_threshold hb (by omega)
    (by norm_num; linarith) hcut
  by_cases hk2 : k≤2
  · have hkk : (k : ℝ)*((k : ℝ)+1)≤10 := by interval_cases k <;> norm_num
    exact half_endpoint_of_small_cut (by omega) hd hkn hkk he
  · have hk3 : k=3 := by omega
    subst k
    have hp := partial_le_triangle d (1/(10 : ℝ)) (show 2≤9 by omega)
    unfold halfEndpoint frameTriangle
    norm_num only [Nat.cast_ofNat,Nat.reduceSub] at he hp ⊢
    rw [he]
    linarith

variable {q ℓ : ℕ} [NeZero q]

/-- Convexification of the actual common birth frame at its two allowed
bottom-mass endpoints.  No actual object at either endpoint is assumed. -/
theorem score_birth_endpoints (X : Model q ℓ)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    (ℓ : ℝ)*X.score X.d ≤
      max (frameTriangle (ℓ-1) X.d) (halfEndpoint (ℓ-1) X.d) := by
  have hm : (0 : ℝ)<((ℓ-1:ℕ) : ℝ) := by
    exact_mod_cast (show 0<ℓ-1 by have := X.large; omega)
  have hx : 0≤X.d-X.bottomMass :=
    sub_nonneg.mpr (prefixMass_le (X.layers 0) X.positive.le)
  have hxt : X.d-X.bottomMass≤X.d/2 := by linarith
  have hframe : (ℓ : ℝ)*X.score X.d ≤
      X.d-(X.d-X.bottomMass)+
        finiteHoleSum X.d ((1-2*(X.d-X.bottomMass))/((ℓ-1:ℕ) : ℝ)) (ℓ-2) := by
    calc
      (ℓ : ℝ)*X.score X.d ≤ X.bottomMass+
          ∑ j ∈ Finset.range (ℓ-2),
            max 0 (X.d-birthBudget X*((j : ℝ)+1)/(ℓ-1:ℕ)) :=
        score_birth_bound_truncated X hdense hconductor
      _ = _ := by
        rw [sub_sub_cancel]
        congr 1
        unfold finiteHoleSum
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        unfold birthBudget
        ring
  have he := affine_frame_endpoints (d:=X.d) (c:=2)
    (m:=((ℓ-1:ℕ) : ℝ)) (t:=X.d/2) hm (half_pos X.positive) hx hxt (ℓ-2)
  have hn : ℓ-1-1=ℓ-2 := by omega
  have hT : 1-2*(X.d/2)=1-X.d := by ring
  have hM : X.d-X.d/2=X.d/2 := by ring
  simpa only [frameTriangle,halfEndpoint,hn,hT,hM] using hframe.trans he

theorem stair_of_half_endpoint (X : Model q ℓ)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g)
    (hend : halfEndpoint (ℓ - 1) X.d ≤ frameTriangle (ℓ - 1) X.d) :
    X.score X.d ≤ stair ℓ X.d := by
  have hh := (score_birth_endpoints X hdense hconductor).trans (max_le le_rfl hend)
  rw [← stair_numerator (show 2≤ℓ by have := X.large; omega) X.positive.le] at hh
  have hℓ : (0 : ℝ)<ℓ := by exact_mod_cast (show 0<ℓ by have := X.large; omega)
  nlinarith only [hh,hℓ]

theorem stair_seven (X : Model q 7) (hwindow : X.d≤1/3)
    (hdense : X.d/2≤X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 7 X.d :=
  stair_of_half_endpoint X hdense hconductor (endpoint_six X.positive.le hwindow)

theorem stair_eleven_quarter (X : Model q 11) (hwindow : X.d ≤ 1 / 4)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 11 X.d :=
  stair_of_half_endpoint X hdense hconductor (endpoint_ten X.positive.le hwindow)

theorem stair_thirteen_quarter (X : Model q 13) (hwindow : X.d ≤ 1 / 4)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 13 X.d :=
  stair_of_half_endpoint X hdense hconductor (endpoint_twelve X.positive.le hwindow)

theorem stair_seventeen_fifth (X : Model q 17) (hwindow : X.d ≤ 1 / 5)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 17 X.d :=
  stair_of_half_endpoint X hdense hconductor (endpoint_sixteen X.positive.le hwindow)

end Shortcut.W8EX.CoreJia.DenseFixedLow

