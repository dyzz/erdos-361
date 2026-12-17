module
-- W8EX port: verbatim copy of `CoreJia.ZeroTopC0Complete` (port436), module/namespace renamed (tools/port.py).
public import Shortcut.W8EX.Port.C0ModelGrowth
public import Shortcut.W8EX.Port.C0FinitePayment
public import Shortcut.W8EX.Port.CommonPhaseRank

@[expose] public section

namespace CoreJia
end CoreJia

@[expose] public section


/-! P02 on the exact original C0 interval.
One middle hinge threshold covers the high bands. The remaining bands use
fixed ordinary capacities, with the small seven-layer stair branch and the
full same-object complementary-pair strip retained. All reciprocal indices
and all original prime layer counts are included without a finite scan. -/
noncomputable section
open Set
open scoped BigOperators
namespace Shortcut.W8EX.CoreJia.ZeroTopC0Complete
open _root_.CoreJia
open Model Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
open DenseWordBudget DensePositivePrefix MiddlePrefix HalfSupport ModelRestriction
open PrefixPrice C0HingeNumerics C0FinitePayment C0ModelGrowth

variable {q ℓ : ℕ} [NeZero q]

private theorem paid_of_head_bound (X : Model q ℓ)
    (hp : X.bottomMass+prefixSum (fun j => prefixMass (X.layers j) X.d)
      (positiveHeight X) ≤ ((ℓ-1+1:ℕ):ℝ)*X.ordinary) : X.Paid := by
  have hlen : ℓ-1+1=ℓ := by have := X.large; omega
  rw [hlen,← score_eq_height X] at hp
  have hℓ : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by have := X.large; omega)
  exact ((mul_le_mul_iff_right₀ hℓ).mp hp).trans (le_max_right _ _)

/-- The only fifth-band short-head exception is paid by the original
seven-layer stair. No scalar-label or target restriction is imposed. -/
theorem seven_low_payment (X : Model q 7) (hd : X.d ≤ 1/4)
    (hJ : positiveHeight X ≤ 2) (he : X.bottomMass ≤ threshold 5 2 X.d) : X.Paid := by
  have hscore := score_eq_cutoff X hJ (show 2 ≤ 7-1 by omega)
  norm_num [prefixSum,Finset.sum_range_succ] at hscore
  have h1 : prefixMass (X.layers 1) X.d ≤ X.bottomMass :=
    layer_mass_antitone X (Nat.zero_le _) (by omega)
  have h2 := ClosedLayerCap.layer_mass_le_ordinary X (i:=2) (r:=5)
    (by omega) (by omega) (by omega) (by norm_num; linarith only [hd])
  have hbound : 7*X.score X.d ≤ 2*X.bottomMass+X.ordinary := by
    linarith only [hscore,h1,h2]
  by_cases hframe : X.bottomMass ≤ 3*X.ordinary
  · have hs : X.score X.d ≤ X.ordinary := by linarith only [hbound,hframe]
    exact hs.trans (le_max_right _ _)
  · have hlarge : 3*X.ordinary < X.bottomMass := lt_of_not_ge hframe
    have hstair := DenseFixedKernels.stair_partial X (k:=1) (by omega)
    norm_num [threshold] at he
    norm_num only [Nat.cast_one,Nat.reduceSub,Nat.cast_ofNat] at hstair
    have hs : X.score X.d ≤ stair 7 X.d := by
      linarith only [hbound,hlarge,he,hstair,hd]
    exact paid_of_stair_dominates X hs

/-- All generated-support sparse hard C0 objects are paid. The two
unbounded numerical consumers are connected to actual H1 and original caps. -/
theorem paid_generated_sparse (X : Model q ℓ)
    (htop : X.topMass=0)
    (hlower : 1/((ℓ-1:ℕ):ℝ) < X.d) (hupper : X.d < 1/4)
    (hsparse : X.bottomMass ≤ X.d/2) (hhard : 2*X.ordinary < X.bottomMass)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤) : X.Paid := by
  have hu : 0 ≤ X.ordinary :=
    le_csSup (ordinaryValues_bdd X.eta X.positive.le) (Or.inl rfl)
  have hpos : 0 < X.bottomMass := by linarith only [hu,hhard]
  obtain ⟨N,hN,hNm,hNd,hprev,hbase,hoff⟩ := reciprocal_data X hlower hupper
  obtain ⟨h,hh⟩ := X.prime.odd_of_ne_two (by have := X.large; omega)
  have hm : ℓ-1=2*h := by omega
  have hh3 : 3 ≤ h := by have := X.large; omega
  have hJm : positiveHeight X < ℓ-1 := by
    by_contra hn
    have hJtop : positiveHeight X=ℓ-1 := by have := height_le X; omega
    have hp := positive_below_height X
      (show 1 ≤ positiveHeight X by have := X.large; omega) le_rfl
    rw [hJtop] at hp
    change 0 < X.topMass at hp
    rw [htop] at hp
    exact lt_irrefl 0 hp
  have hlow (j : ℕ) (_hj : 1 ≤ j) (hjJ : j ≤ positiveHeight X) :
      prefixMass (X.layers j) X.d ≤ X.bottomMass :=
    layer_mass_antitone X (Nat.zero_le _) (hjJ.trans (height_le X))
  have hcap (r : ℕ) (hr : 1 ≤ r) (htime : ((r-1:ℕ):ℝ)*X.d ≤ 1)
      (j : ℕ) (_hj : 1 ≤ j) (hjJ : j ≤ positiveHeight X) (hgrade : ℓ-1 ≤ r*j) :
      prefixMass (X.layers j) X.d ≤ X.ordinary :=
    ClosedLayerCap.layer_mass_le_ordinary X (hjJ.trans (height_le X)) hr hgrade htime
  have htwo (hN6 : 6 ≤ N) : 2*positiveHeight X < ℓ-1 := by
    have ht := twofold_reachable hN6 hu hbase hoff
    have hj := height_lt_threshold X hsparse hpos hgen (a:=N-2)
      (by omega) (by omega) hNd hprev (ht.trans hhard.le)
    simpa only [show N-(N-2)=2 by omega] using hj
  let a : ℕ := (N-1)/2
  have ha : 1 ≤ a := by dsimp only [a]; omega
  have haN : a ≤ N := by dsimp only [a]; omega
  by_cases hhigh : threshold N a X.d ≤ X.bottomMass
  · have hJ := height_lt_threshold X hsparse hpos hgen ha haN hNd hprev hhigh
    have htime : ((N-1:ℕ):ℝ)*X.d ≤ 1 := by
      simpa only [Nat.cast_sub (show 1 ≤ N by omega),Nat.cast_one] using hprev
    apply paid_of_head_bound X
    apply high_band_payment (fun j => prefixMass (X.layers j) X.d)
      (by omega) hNm (r:=N-a) (by dsimp only [a]; omega) hJ hu
      (by have hp := window_price (show 0 < N by omega) hbase hoff; linarith only [hp,hsparse])
      hlow (hcap N (by omega) htime)
  · have he : X.bottomMass ≤ threshold N a X.d := (lt_of_not_ge hhigh).le
    by_cases hN7 : 7 ≤ N
    · have hecheap := he.trans (middle_threshold_price (show 0 < N by omega)
        (show 3 ≤ a by dsimp only [a]; omega)
        (show N ≤ 2*a+2 by dsimp only [a]; omega) hu hbase hoff)
      have hJ : positiveHeight X < h := by have hh := htwo (by omega); omega
      have hNr : (7:ℝ) ≤ N := by exact_mod_cast hN7
      have htime : ((7-1:ℕ):ℝ)*X.d ≤ 1 := by
        norm_num only [Nat.reduceSub,Nat.cast_ofNat]
        have hh := mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ (N:ℝ)-1 by linarith) X.positive.le
        linarith only [hh,hprev]
      exact paid_of_head_bound X (seventh_short_payment
        (fun j => prefixMass (X.layers j) X.d) hm hh3 hJ hu hecheap hlow
          (hcap 7 (by omega) htime))
    · have hcases : N=5 ∨ N=6 := by omega
      rcases hcases with rfl | rfl
      · have he2 : X.bottomMass ≤ threshold 5 2 X.d := by simpa only [a] using he
        have hb : (1/30:ℝ) ≤ X.ordinary := by norm_num at hbase; exact hbase
        have ho : X.d-1/5 ≤ X.ordinary := by simpa only [Nat.cast_ofNat] using hoff
        have htime : ((5-1:ℕ):ℝ)*X.d ≤ 1 := by norm_num; linarith only [hupper]
        by_cases he3 : threshold 5 3 X.d ≤ X.bottomMass
        · have hJtwo := height_lt_threshold X hsparse hpos hgen
            (N:=5) (a:=3) (by omega) (by omega) hNd hprev he3
          have hJ : positiveHeight X < h := by norm_num only [Nat.reduceSub] at hJtwo; omega
          by_cases hℓ7 : ℓ=7
          · cases hℓ7
            exact seven_low_payment X hupper.le (by omega) he2
          · have hh4 : 4 ≤ h := by have := X.large; omega
            have ht := threshold_price (N:=5) (q:=2) (by omega) (by omega) hbase hoff
            norm_num only [Nat.cast_ofNat] at ht
            have hecheap : X.bottomMass ≤ (19/6:ℝ)*X.ordinary := by
              have hh := he2.trans ht
              norm_num at hh
              exact hh
            exact paid_of_head_bound X (fifth_short_payment
              (fun j => prefixMass (X.layers j) X.d) hm hh4 hJ hu hecheap hlow
                (hcap 5 (by omega) htime))
        · have he3' : X.bottomMass ≤ threshold 5 3 X.d := (lt_of_not_ge he3).le
          have ht := threshold_price (N:=5) (q:=3) (by omega) (by omega) hbase hoff
          norm_num only [Nat.cast_ofNat] at ht
          have hecheap : X.bottomMass ≤ (13/6:ℝ)*X.ordinary := by
            have hh := he3'.trans ht
            norm_num at hh
            exact hh
          apply paid_of_head_bound X
          apply thin_payment (fun j => prefixMass (X.layers j) X.d)
            hm hh3 hJm hu hhard.le hecheap hlow (hcap 5 (by omega) htime)
          intro j hj hjJ hcomp
          exact fifth_pair_bound X hsparse hgen hupper.le hhard.le hb ho he3'
            (hjJ.trans (height_le X)) (by omega) (by omega)
            (positive_below_height X hj hjJ)
            (positive_below_height X (by omega) hcomp)
      · have he2 : X.bottomMass ≤ threshold 6 2 X.d := by simpa only [a] using he
        have hJ : positiveHeight X < h := by have hh := htwo (by omega); omega
        have hm8 : ℓ-1 ≠ 8 := by
          intro hh
          have hℓ : ℓ=9 := by have := X.large; omega
          have hp := X.prime
          rw [hℓ] at hp
          norm_num at hp
        have ht := threshold_price (N:=6) (q:=2) (by omega) (by omega) hbase hoff
        norm_num only [Nat.cast_ofNat] at ht
        have hecheap : X.bottomMass ≤ (11/3:ℝ)*X.ordinary := by
          have hh := he2.trans ht
          norm_num at hh
          exact hh
        have htime : ((6-1:ℕ):ℝ)*X.d ≤ 1 := by norm_num at hprev ⊢; exact hprev
        exact paid_of_head_bound X (sixth_short_payment
          (fun j => prefixMass (X.layers j) X.d) hm hh3 hm8 hJ hu hecheap hlow
            (hcap 6 (by omega) htime))

/-- Complete C0 payment on generated support, including the exact half
density and zero-TOP ordinary frame boundaries. -/
theorem paid_generated_c0 (X : Model q ℓ) (htop : X.topMass=0)
    (hlower : 1/((ℓ-1:ℕ):ℝ) < X.d) (hupper : X.d < 1/4)
    (hgen : AddSubgroup.closure {g | (prefixSource X 0 g).Nonempty}=⊤) : X.Paid := by
  by_cases hdense : X.d/2 ≤ X.bottomMass
  · exact DenseSmallComplete.denseSmall q ℓ X (by linarith only [hupper]) hdense
  · have hsparse : X.bottomMass ≤ X.d/2 := (lt_of_not_ge hdense).le
    by_cases hframe : X.bottomMass ≤ 2*X.ordinary
    · have hf := middle_layer_frame X
      rw [htop] at hf
      have hℓ : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by have := X.large; omega)
      have hs : (ℓ:ℝ)*X.score X.d ≤ (ℓ:ℝ)*X.ordinary := by linarith only [hf,hframe]
      exact ((mul_le_mul_iff_right₀ hℓ).mp hs).trans (le_max_right _ _)
    · exact paid_generated_sparse X htop hlower hupper hsparse (lt_of_not_ge hframe) hgen

/-- Original label restriction and exact normalization close every model
in the original C0 interval, with all actual atoms retained. -/
theorem paid_zero_top_c0 (X : Model q ℓ) (htop : X.topMass=0)
    (hlower : 1/((ℓ-1:ℕ):ℝ) < X.d) (hupper : X.d < 1/4) : X.Paid := by
  classical
  let H := AddSubgroup.closure (prefixLabels X)
  by_cases hη : X.eta ∈ H
  · let Y := restrict X H hη
    have hsupport : prefixLabels X ⊆ H := AddSubgroup.subset_closure
    have htopY : Y.topMass=0 := by
      have he := restrict_layer_mass X H hη hsupport (i:=ℓ-1) le_rfl
      change X.topMass=ratio H*Y.topMass at he
      rw [htop] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (ratio_pos H).ne'
    have hgen : AddSubgroup.closure {g | (prefixSource Y 0 g).Nonempty}=⊤ :=
      restricted_prefix_generates X hη
    exact paid_of_restrict X H hη hsupport
      (paid_generated_c0 Y htopY hlower hupper hgen)
  · exact paid_of_target_outside_generated_support X hη


end Shortcut.W8EX.CoreJia.ZeroTopC0Complete

