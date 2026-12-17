module
-- W8EX port: verbatim copy of `CoreJia.DenseFixedKernels` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.DenseFixedLow
public import Shortcut.W8EX.Port.DensePositivePrefix
public import Shortcut.W8EX.Port.DenseReflectedPrice

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! Complete actual fixed-layer conductor kernels. The highest positive
mass grade is exhaustive, and every word still uses the original fibres.
The reflected common price shortens the eleven- and thirteen-layer cases;
the seventeen-layer quarter case retains its actual fourfold tail costs. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.DenseFixedKernels
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open DenseFixedLow DensePositivePrefix DenseMassPrice DenseReflectedPrice
open DenseWordBudget PrefixPrice SmallHoleBudget TriangleBounds

variable {q ℓ : ℕ} [NeZero q]

/-- Every untruncated initial arithmetic sum is a lower bound for the
same original stair, including all its zero and positive breakpoints. -/
theorem stair_partial (X : Model q ℓ) {k : ℕ} (hk : k ≤ ℓ-2) :
    ((k : ℝ)+1)*X.d-(k : ℝ)*((k : ℝ)+1)/(2*((ℓ-1:ℕ) : ℝ)) ≤
      (ℓ : ℝ)*stair ℓ X.d := by
  rw [stair_numerator (show 2 ≤ ℓ by have := X.large; omega) X.positive.le]
  have hn : ℓ-1-1=ℓ-2 := by omega
  have hp := partial_le_triangle X.d (1/((ℓ-1:ℕ) : ℝ)) hk
  unfold frameTriangle
  rw [hn]
  calc
    ((k : ℝ)+1)*X.d-(k : ℝ)*((k : ℝ)+1)/(2*((ℓ-1:ℕ) : ℝ)) =
        X.d+((k : ℝ)*X.d-(k : ℝ)*((k : ℝ)+1)*(1/((ℓ-1:ℕ) : ℝ))/2) := by ring
    _ ≤ X.d+finiteHoleSum X.d (1/((ℓ-1:ℕ) : ℝ)) (ℓ-2) :=
      add_le_add le_rfl hp

private theorem stair_of_height_price (X : Model q ℓ)
    (hJ : positiveHeight X ≤ ℓ-2)
    (hquad : (positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1) ≤
      2*((ℓ-1:ℕ) : ℝ))
    (hprice : X.bottomMass+
      prefixSum (fun i => prefixMass (X.layers i) X.d) (positiveHeight X) ≤
      ((positiveHeight X : ℝ)+1)*X.d-
        (positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1)/(2*((ℓ-1:ℕ) : ℝ))+
        (X.d-X.bottomMass)*
          ((positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1)/(2*((ℓ-1:ℕ) : ℝ))-1)) :
    X.score X.d ≤ stair ℓ X.d := by
  have hm : (0 : ℝ) < ((ℓ-1:ℕ) : ℝ) := by
    exact_mod_cast (show 0 < ℓ-1 by have := X.large; omega)
  have hc : (positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1)/
      (2*((ℓ-1:ℕ) : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr hquad
  have hx : 0 ≤ X.d-X.bottomMass :=
    sub_nonneg.mpr (prefixMass_le (X.layers 0) X.positive.le)
  have hcost := mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hc)
  have hs := stair_partial X hJ
  have he := score_eq_height X
  have hscale : (0 : ℝ) < ℓ := by
    exact_mod_cast (show 0 < ℓ by have := X.large; omega)
  nlinarith only [hprice,hcost,hs,he,hscale]

/-- A short repeated crossing word bounds the actual layer mass even
when that prefix has mass zero and still contains isolated points. -/
theorem mass_le_short_repetition (X : Model q ℓ)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g)
    {i k : ℕ} (hi : i ≤ ℓ-1) (hk : 0 < k) (hgrade : ℓ-1 ≤ k*i)
    (hwindow : (k : ℝ)*X.d ≤ 1) :
    prefixMass (X.layers i) X.d ≤ (X.d-X.bottomMass)/(k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 ≤ X.d-X.bottomMass :=
    sub_nonneg.mpr (prefixMass_le (X.layers 0) X.positive.le)
  by_cases hpos : 0 < prefixMass (X.layers i) X.d
  · have hw := finite_word_mass_bound X hdense hconductor
      (fun _ : Fin k => i) (fun _ => hi) (by simpa using hgrade) (fun _ => hpos)
    rw [max_eq_left (by linarith : (k : ℝ)*X.d-1 ≤ 0),add_zero] at hw
    have hh : X.bottomMass+(k : ℝ)*prefixMass (X.layers i) X.d ≤ X.d := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hw
    apply (le_div_iff₀ hkR).mpr
    nlinarith only [hh]
  · exact (le_of_not_gt hpos).trans (div_nonneg hx hkR.le)

theorem stair_eleven_upper (X : Model q 11)
    (hlower : 1 / 4 ≤ X.d) (hupper : X.d ≤ 1 / 3)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 11 X.d := by
  have hh := height_mul_lt X (k:=2) (by norm_num; linarith) hdense hconductor
  have hJ : positiveHeight X ≤ 4 := by omega
  have hquadN : positiveHeight X*(positiveHeight X+1) ≤ 20 := by
    have h := Nat.mul_le_mul hJ (Nat.add_le_add_right hJ 1)
    simpa using h
  have hquad : (positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1) ≤ 20 := by
    exact_mod_cast hquadN
  apply stair_of_height_price X (by omega)
    (by norm_num only [Nat.reduceSub,Nat.cast_ofNat]; linarith)
  exact full_prefix_mass_bound X hdense hconductor hlower hupper (height_le X)
    (fun j hj hjJ => positive_below_height X hj hjJ)

theorem stair_thirteen_upper (X : Model q 13)
    (hlower : 1 / 4 ≤ X.d) (hupper : X.d ≤ 1 / 3)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 13 X.d := by
  have hh := height_mul_lt X (k:=2) (by norm_num; linarith) hdense hconductor
  have hJ : positiveHeight X ≤ 5 := by omega
  have hprice := full_prefix_mass_bound X hdense hconductor hlower hupper (height_le X)
    (fun j hj hjJ => positive_below_height X hj hjJ)
  by_cases hJ4 : positiveHeight X ≤ 4
  · have hquadN : positiveHeight X*(positiveHeight X+1) ≤ 20 := by
      have h := Nat.mul_le_mul hJ4 (Nat.add_le_add_right hJ4 1)
      simpa using h
    have hquad : (positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1) ≤ 20 := by
      exact_mod_cast hquadN
    exact stair_of_height_price X (by omega)
      (by norm_num only [Nat.reduceSub,Nat.cast_ofNat]; linarith) hprice
  · have hJ5 : positiveHeight X=5 := by omega
    have he := score_eq_height X
    have hs := stair_partial X (k:=3) (by omega)
    rw [hJ5] at hprice he
    norm_num only [Nat.cast_ofNat,Nat.reduceSub] at hprice he hs
    linarith

theorem stair_seventeen_upper_quarter (X : Model q 17)
    (hlower : 1 / 5 ≤ X.d) (hupper : X.d ≤ 1 / 4)
    (hdense : X.d / 2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2 * (X.d - X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 17 X.d := by
  have hh := height_mul_lt X (k:=3) (by norm_num; linarith) hdense hconductor
  have hJ : positiveHeight X ≤ 5 := by omega
  by_cases hJ3 : positiveHeight X ≤ 3
  · have hprice := head_mass_bound X hdense hconductor (height_le X)
      (n:=6) (by omega) (by omega) (by norm_num; linarith)
      (fun j hj hjJ => positive_below_height X hj hjJ)
    have hquadN : positiveHeight X*(positiveHeight X+1) ≤ 12 := by
      have h := Nat.mul_le_mul hJ3 (Nat.add_le_add_right hJ3 1)
      simpa using h
    have hquad : (positiveHeight X : ℝ)*((positiveHeight X : ℝ)+1) ≤ 12 := by
      exact_mod_cast hquadN
    exact stair_of_height_price X (by omega)
      (by norm_num only [Nat.reduceSub,Nat.cast_ofNat]; linarith) hprice
  · have hhead := head_mass_bound X hdense hconductor
      (p:=3) (n:=6) (by omega) (by omega) (by omega) (by norm_num; linarith)
      (fun j hj hj3 => positive_below_height X hj (by omega))
    have h4 := mass_le_short_repetition X hdense hconductor
      (i:=4) (k:=4) (by omega) (by omega) (by omega) (by norm_num; linarith)
    have h5 := mass_le_short_repetition X hdense hconductor
      (i:=5) (k:=4) (by omega) (by omega) (by omega) (by norm_num; linarith)
    have he := score_eq_cutoff X hJ (show 5 ≤ 17-1 by omega)
    have hs := stair_partial X (k:=3) (by omega)
    have hx : 0 ≤ X.d-X.bottomMass :=
      sub_nonneg.mpr (prefixMass_le (X.layers 0) X.positive.le)
    norm_num [prefixSum,Finset.sum_range_succ] at hhead he
    norm_num only [Nat.cast_ofNat,Nat.reduceSub] at h4 h5 hs
    linarith

/-- The full closed one-third window for eleven layers. -/
theorem stair_eleven (X : Model q 11) (hwindow : X.d ≤ 1/3)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 11 X.d := by
  by_cases hquarter : X.d ≤ 1/4
  · exact stair_eleven_quarter X hquarter hdense hconductor
  · exact stair_eleven_upper X (lt_of_not_ge hquarter).le hwindow hdense hconductor

/-- The full closed one-third window for thirteen layers. -/
theorem stair_thirteen (X : Model q 13) (hwindow : X.d ≤ 1/3)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 13 X.d := by
  by_cases hquarter : X.d ≤ 1/4
  · exact stair_thirteen_quarter X hquarter hdense hconductor
  · exact stair_thirteen_upper X (lt_of_not_ge hquarter).le hwindow hdense hconductor

/-- The full closed quarter window for seventeen layers. -/
theorem stair_seventeen_quarter (X : Model q 17) (hwindow : X.d ≤ 1/4)
    (hdense : X.d/2 ≤ X.bottomMass)
    (hconductor : ∀ g, Ici (2*(X.d-X.bottomMass)) ⊆ X.layers 0 g) :
    X.score X.d ≤ stair 17 X.d := by
  by_cases hfifth : X.d ≤ 1/5
  · exact stair_seventeen_fifth X hfifth hdense hconductor
  · exact stair_seventeen_upper_quarter X (lt_of_not_ge hfifth).le hwindow hdense hconductor

end Shortcut.W8EX.CoreJia.DenseFixedKernels

