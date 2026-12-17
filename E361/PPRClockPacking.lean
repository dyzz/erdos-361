module
public import PrefixGeometry
public import CheckAxioms

@[expose] public section


set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators

namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations

private def reversedIndex (N : ℕ) (i : Fin N) : Fin N :=
  ⟨N - 1 - i.val, by have := i.isLt; omega⟩

private def halfRotatedIndex (N : ℕ) (i : Fin N) : Fin N :=
  ⟨if i.val + N / 2 < N then i.val + N / 2 else i.val + N / 2 - N,
    by have := i.isLt; split <;> omega⟩

private def thirdBalancedIndex (N : ℕ) (i : Fin N) : Fin N :=
  ⟨if i.val + N / 2 < N then N - 1 - 2 * i.val
    else 2 * N - 2 + N % 2 - 2 * i.val,
    by have := i.isLt; split <;> omega⟩

private noncomputable def finitePerm {N : ℕ} (f : Fin N → Fin N)
    (hf : Function.Injective f) : Fin N ≃ Fin N :=
  Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

private noncomputable def reversedPerm (N : ℕ) : Fin N ≃ Fin N :=
  finitePerm (reversedIndex N) (by
    intro i j h
    have h' := congrArg Fin.val h
    have := i.isLt
    have := j.isLt
    simp only [reversedIndex] at h'
    exact Fin.ext (by omega))

private noncomputable def halfRotatedPerm (N : ℕ) : Fin N ≃ Fin N :=
  finitePerm (halfRotatedIndex N) (by
    intro i j h
    have h' := congrArg Fin.val h
    have := i.isLt
    have := j.isLt
    simp only [halfRotatedIndex] at h'
    split_ifs at h' <;> exact Fin.ext (by omega))

private noncomputable def thirdBalancedPerm (N : ℕ) : Fin N ≃ Fin N :=
  finitePerm (thirdBalancedIndex N) (by
    intro i j h
    have h' := congrArg Fin.val h
    have := i.isLt
    have := j.isLt
    simp only [thirdBalancedIndex] at h'
    split_ifs at h' <;> exact Fin.ext (by omega))

private theorem reversedPerm_sum (N : ℕ) (i : Fin N) :
    i.val + (reversedPerm N i).val = N - 1 := by
  have := i.isLt
  change i.val + (N - 1 - i.val) = N - 1
  omega

private theorem threePerm_sum (N : ℕ) (i : Fin N) :
    i.val + (halfRotatedPerm N i).val + (thirdBalancedPerm N i).val ≤
      (3 * (N - 1) + 1) / 2 := by
  have := i.isLt
  change i.val +
      (if i.val + N / 2 < N then i.val + N / 2 else i.val + N / 2 - N) +
      (if i.val + N / 2 < N then N - 1 - 2 * i.val
        else 2 * N - 2 + N % 2 - 2 * i.val) ≤ (3 * (N - 1) + 1) / 2
  split_ifs <;> omega

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q}

private theorem completed_prefix_after_one (hΩ : TargetAdmissible Ω ν)
    {t : ℝ} (ht : 1 ≤ t) :
    prefixMass (ReturnCompletion.completed Ω ν) t = 1 / 2 + (t - 1) := by
  have he : (∫ x in (1 : ℝ)..t, ReturnReflection.density Ω ν x) = t - 1 := by
    calc
      _ = ∫ _ in (1 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le ht]
        intro x hx
        have hmem (g : Q) : x ∈ ReturnCompletion.completed Ω ν g :=
          Or.inr (Or.inr (Or.inr hx.1))
        have hq : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp [ReturnReflection.density, ReturnReflection.occupancy, hmem, hq]
      _ = _ := by simp
  rw [ReturnReflection.mass_integral hΩ.toZeroFibre (by linarith)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ReturnReflection.density_integrable hΩ.toZeroFibre 0 1)
    (ReturnReflection.density_integrable hΩ.toZeroFibre 1 t),
    ← ReturnReflection.mass_integral hΩ.toZeroFibre zero_le_one,
    ReturnReflection.mass_one hΩ.toZeroFibre, he]

/-- The qualified clock window on the actual return completion is
superadditive all the way to the closed horizon 1+b. -/
private theorem qualified_completed_window_extended (hΩ : TargetAdmissible Ω ν)
    {b : ℝ} {z : Q} (hb : 0 < b) (hb' : b ≤ 1 / 2) (hz : b ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) :
    let G := prefixMass (ReturnCompletion.completed Ω ν)
    let W := fun t : ℝ => G t - G (t - b)
    (∀ t, 0 ≤ t → t ≤ 1 + b → W (1 + b - t) = b - W t) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 + b → W x + W y ≤ W (x + y)) := by
  let G := prefixMass (ReturnCompletion.completed Ω ν)
  let W (t : ℝ) := G t - G (t - b)
  change (∀ t, 0 ≤ t → t ≤ 1 + b → W (1 + b - t) = b - W t) ∧
    (∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 + b → W x + W y ≤ W (x + y))
  have hzero {t : ℝ} (ht : t ≤ 0) : G t = 0 := by
    simp [G, prefixMass, intervalMass_nonpos _ ht]
  have hsmall (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ b) : W (1 + b - t) = b - W t := by
    have h₁ := completed_prefix_after_one hΩ (show 1 ≤ 1 + b - t by linarith)
    have h₂ := ReturnReflection.mass_reflection hΩ.toZeroFibre ht (by linarith)
    change G (1 + b - t) = _ at h₁
    change G (1 - t) - G t = _ at h₂
    dsimp only [W]
    rw [hzero (show t - b ≤ 0 by linarith), show 1 + b - t - b = 1 - t by ring]
    linarith only [h₁, h₂]
  have href (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 + b) : W (1 + b - t) = b - W t := by
    by_cases hl : t ≤ b
    · exact hsmall t ht hl
    by_cases hu : t ≤ 1
    · have h₁ := ReturnReflection.mass_reflection hΩ.toZeroFibre ht hu
      have h₂ := ReturnReflection.mass_reflection hΩ.toZeroFibre (t := t - b)
        (by linarith) (by linarith)
      change G (1 - t) - G t = _ at h₁
      change G (1 - (t - b)) - G (t - b) = _ at h₂
      dsimp only [W]
      rw [show 1 + b - t = 1 - (t - b) by ring, show 1 - (t - b) - b = 1 - t by ring]
      linarith only [h₁, h₂]
    · have h := hsmall (1 + b - t) (by linarith) (by linarith)
      rw [show 1 + b - (1 + b - t) = t by ring] at h
      linarith only [h]
  refine ⟨href, ?_⟩
  have hext (x y : ℝ) (hx : 0 ≤ x) (hy : b ≤ y) (hxy : x + y ≤ 1 + b) :
      W x + W y ≤ W (x + y) := by
    let w := 1 + b - (x + y)
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have h₁ := ReturnWindowSum.window_sum hΩ.toZeroFibre hb hz hgen hx hw
      (show x + w ≤ 1 by dsimp [w]; linarith)
    change W x + W w ≤ W (x + w) at h₁
    rw [show x + w = 1 + b - y by dsimp [w]; ring,
      href y (hb.le.trans hy) (by linarith)] at h₁
    have h₂ := href (x + y) (by linarith) hxy
    change W w = b - W (x + y) at h₂
    linarith only [h₁, h₂]
  intro x y hx hy hxy
  by_cases h : x + y ≤ 1
  · exact ReturnWindowSum.window_sum hΩ.toZeroFibre hb hz hgen hx hy h
  by_cases hy' : b ≤ y
  · exact hext x y hx hy' hxy
  have hx' : b ≤ x := by linarith
  simpa only [add_comm] using hext y x hy hx' (by simpa only [add_comm] using hxy)

/-- Joint-window row on the common completion, including the portion
from horizon one up to the actual qualified-clock budget. -/
theorem qualified_completed_window_sum (hΩ : TargetAdmissible Ω ν)
    {b x y : ℝ} {z : Q} (hb : 0 < b) (hb' : b ≤ 1/2) (hz : b ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbudget : x+y ≤ 1+b) :
    let F := prefixMass (ReturnCompletion.completed Ω ν)
    (F x-F (x-b))+(F y-F (y-b)) ≤ F (x+y)-F (x+y-b) :=
  (qualified_completed_window_extended hΩ hb hb' hz hgen).2 x y hx hy hbudget

/-- The exact BR row with actual first-clock qualification. Cutoffs below
the clock and cutoffs in the completion are permitted by the same budget. -/
theorem qualified_completed_pack (hΩ : TargetAdmissible Ω ν)
    {b : ℝ} {z : Q} (hb : 0 < b) (hb' : b ≤ 1/2) (hz : b ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (cuts : List ℝ)
    (hcuts : ∀ x ∈ cuts, 0 ≤ x) (hbudget : cuts.sum ≤ 1+b) :
    let F := prefixMass (ReturnCompletion.completed Ω ν)
    (cuts.map (fun t => F t-F (t-b))).sum ≤ b := by
  let F := prefixMass (ReturnCompletion.completed Ω ν)
  let W (t : ℝ) := F t-F (t-b)
  obtain ⟨href,hadd⟩ := qualified_completed_window_extended hΩ hb hb' hz hgen
  change (cuts.map W).sum ≤ b
  have hfold : ∀ xs : List ℝ, (∀ x ∈ xs, 0 ≤ x) → xs.sum ≤ 1+b →
      (xs.map W).sum ≤ W xs.sum := by
    intro xs
    induction xs with
    | nil =>
      intro _ _
      simpa only [List.map_nil,List.sum_nil,W] using
        sub_nonneg.mpr (prefixMass_mono _ (show 0-b ≤ 0 by linarith only [hb]))
    | cons x xs ih =>
      intro hnon hfit
      have hx := hnon x (List.mem_cons_self)
      have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hnon y (List.mem_cons_of_mem _ hy)
      have hsum : 0 ≤ xs.sum := List.sum_nonneg hxs
      change x+xs.sum ≤ _ at hfit
      have hj := hadd x xs.sum hx hsum hfit
      change W x+W xs.sum ≤ W (x+xs.sum) at hj
      simp only [List.map_cons,List.sum_cons]
      exact (add_le_add_right (ih hxs (by linarith only [hx,hfit])) (W x)).trans
        (by simpa only [add_comm] using hj)
  have hbound := ReturnWindows.window_monotone hΩ.toZeroFibre hz hbudget
  change W cuts.sum ≤ W (1+b) at hbound
  have hzero : W 0 = 0 := by
    simp [W,F,prefixMass,intervalMass_nonpos _ (show (0:ℝ) ≤ 0 by norm_num),
      intervalMass_nonpos _ (neg_nonpos.mpr hb.le)]
  have htotal := href 0 (by norm_num) (by linarith only [hb])
  change W (1+b-0) = b-W 0 at htotal
  rw [sub_zero,hzero,sub_zero] at htotal
  exact (hfold cuts hcuts hbudget).trans (hbound.trans_eq htotal)

/-- Claim 487 (4), on the same actual first window. -/
theorem qualified_clock_first_prefix (hΩ : TargetAdmissible Ω ν)
    {b u : ℝ} {z : Q} (hb : 0 < b) (hb' : b ≤ 1 / 2) (hz : b ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (hu : 0 ≤ u) (hu' : u ≤ b) :
    prefixMass Ω u ≤ b * u := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · simp [prefixMass, intervalMass_nonpos _ (le_refl (0 : ℝ))]
  let G := prefixMass (ReturnCompletion.completed Ω ν)
  let W (t : ℝ) := G t - G (t - b)
  have hW₀ : W 0 = 0 := by
    simp [W, G, prefixMass, intervalMass_nonpos _ (neg_nonpos.mpr hb.le),
      intervalMass_nonpos _ (le_refl (0 : ℝ))]
  have hWu : W u = prefixMass Ω u := by
    have hzero : G (u - b) = 0 := by simp [G, prefixMass, intervalMass_nonpos _ (by linarith : u-b ≤ 0)]
    simp [W, G, ReturnCompletion.completed_mass hΩ.toZeroFibre (hu'.trans hb'),
      show prefixMass (ReturnCompletion.completed Ω ν) (u - b) = 0 from hzero]
  obtain ⟨_, hadd⟩ := qualified_completed_window_extended hΩ hb hb' hz hgen
  change (∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 + b → W x + W y ≤ W (x + y)) at hadd
  have hiter (n : ℕ) (hn : (n : ℝ) * u ≤ 1 + b) :
      (n : ℝ) * W u ≤ W ((n : ℝ) * u) := by
    induction n with
    | zero => simp [hW₀]
    | succ n ih =>
      push_cast at hn ⊢
      simp only [add_mul, one_mul] at hn ⊢
      have h₁ := hadd ((n : ℝ) * u) u (by positivity) hu.le hn
      linarith only [ih (by linarith), h₁]
  let n := ⌊(1 + b) / u⌋₊
  have hb₁ : 0 ≤ 1 + b := by linarith
  have hn := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hb₁ hu.le))
  have hn' : 1 ≤ (n : ℝ) * u := by
    have h := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((1 + b) / u))
    nlinarith only [h, hu']
  have hw := hiter n hn
  have hcap : W ((n : ℝ) * u) ≤ b := by
    have h := prefixMass_lipschitz (ReturnCompletion.completed Ω ν)
      (show (n : ℝ) * u - b ≤ (n : ℝ) * u by linarith)
    dsimp only [W, G]
    linarith only [h]
  have hp := mul_le_mul_of_nonneg_right (hw.trans hcap) hu.le
  have hs := mul_le_mul_of_nonneg_right hn' (prefixMass_nonneg Ω u)
  rw [hWu] at hp
  nlinarith only [hp, hs]

/-- Repeated uses of two original prefix windows. The shorter cutoff may
lie below the actual clock. -/
theorem qualified_clock_two_repeat (hΩ : TargetAdmissible Ω ν)
    {b s t : ℝ} {z : Q} (hb : 0 < b) (hb' : b ≤ 1 / 2) (hz : b ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : s ≤ 1 / 2) (ht' : t ≤ 1 / 2)
    (k : ℕ) (hk : 0 < k) (hfit : (k : ℝ) * (s + t) ≤ 1 + b) :
    (k : ℝ) * ((prefixMass Ω s - prefixMass Ω (s - b)) +
      (prefixMass Ω t - prefixMass Ω (t - b))) ≤ b := by
  let G := prefixMass (ReturnCompletion.completed Ω ν)
  let W (x : ℝ) := G x - G (x - b)
  obtain ⟨_, hadd⟩ := qualified_completed_window_extended hΩ hb hb' hz hgen
  change (∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 + b → W x + W y ≤ W (x + y)) at hadd
  have hiter (n : ℕ) (hn : (n : ℝ) * (s + t) ≤ 1 + b) :
      (n : ℝ) * W (s + t) ≤ W ((n : ℝ) * (s + t)) := by
    induction n with
    | zero =>
      have hnon : 0 ≤ W 0 := sub_nonneg.mpr (prefixMass_mono _ (by linarith))
      simpa using hnon
    | succ n ih =>
      push_cast at hn ⊢
      simp only [add_mul, one_mul] at hn ⊢
      have h := hadd ((n : ℝ) * (s + t)) (s + t)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hs ht)) (add_nonneg hs ht) hn
      linarith only [h, ih (by linarith)]
  have hfit₁ : s + t ≤ 1 + b := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hfit, mul_le_mul_of_nonneg_right hk' (add_nonneg hs ht)]
  have h₁ := mul_le_mul_of_nonneg_left (hadd s t hs ht hfit₁) (Nat.cast_nonneg k)
  have h₂ := prefixMass_lipschitz (ReturnCompletion.completed Ω ν)
    (show (k : ℝ) * (s + t) - b ≤ (k : ℝ) * (s + t) by linarith)
  have hcap : W ((k : ℝ) * (s + t)) ≤ b := by dsimp only [W, G]; linarith only [h₂]
  have hpay := (h₁.trans (hiter k hfit)).trans hcap
  have he (x : ℝ) (hx : x ≤ 1 / 2) : W x = prefixMass Ω x - prefixMass Ω (x - b) := by
    dsimp only [W, G]
    rw [ReturnCompletion.completed_mass hΩ.toZeroFibre hx,
      ReturnCompletion.completed_mass hΩ.toZeroFibre (by linarith : x - b ≤ 1 / 2)]
  rwa [he s hs', he t ht'] at hpay

/-- Claim 487's balanced packing for an arithmetic progression of actual
window cutoffs. Two complementary orders and three balanced orders give
all even and odd multiplicities. -/
theorem qualified_clock_balanced_pack (hΩ : TargetAdmissible Ω ν)
    {b u : ℝ} {z : Q} (hb : 0 < b) (hz : b ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) {N h : ℕ} (hh : 2 ≤ h)
    (hcuts : ∀ i : Fin N, b ≤ u + (i.val : ℝ) * b ∧ u + (i.val : ℝ) * b ≤ 1 / 2)
    (hbudget : (h : ℝ) * u + (((h * (N - 1) + 1) / 2 : ℕ) : ℝ) * b ≤ 1 + b) :
    (h : ℝ) * (∑ i : Fin N, (prefixMass Ω (u + (i.val : ℝ) * b) -
      prefixMass Ω (u + (i.val : ℝ) * b - b))) ≤ (N : ℝ) * b := by
  let t (i : Fin N) : ℝ := u + (i.val : ℝ) * b
  let w (i : Fin N) : ℝ := prefixMass Ω (t i) - prefixMass Ω (t i - b)
  change (h : ℝ) * (∑ i, w i) ≤ (N : ℝ) * b
  let r := reversedPerm N
  let s := halfRotatedPerm N
  let v := thirdBalancedPerm N
  have hp (i : Fin N) : t i + t (r i) = 2 * u + ((N - 1 : ℕ) : ℝ) * b := by
    have he : (i.val : ℝ) + ((r i).val : ℝ) = ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast reversedPerm_sum N i
    dsimp [t]
    linear_combination b * he
  have ht (i : Fin N) : t i + t (s i) + t (v i) ≤
      3 * u + (((3 * (N - 1) + 1) / 2 : ℕ) : ℝ) * b := by
    have he : (i.val : ℝ) + ((s i).val : ℝ) + ((v i).val : ℝ) ≤
        (((3 * (N - 1) + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast threePerm_sum N i
    dsimp [t]
    nlinarith only [mul_le_mul_of_nonneg_right he hb.le]
  have hpw (k : ℕ) (i : Fin N) (xs : List ℝ)
      (hxs : ∀ x ∈ xs, b ≤ x ∧ x ≤ 1 / 2)
      (hsum : (k : ℝ) * (t i + t (r i)) + xs.sum ≤ 1 + b) :
      (k : ℝ) * (w i + w (r i)) +
        (xs.map (fun x => prefixMass Ω x - prefixMass Ω (x - b))).sum ≤ b := by
    let cuts := List.replicate k (t i) ++ List.replicate k (t (r i)) ++ xs
    have hc : ∀ x ∈ cuts, b ≤ x ∧ x ≤ 1 / 2 := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rw [List.eq_of_mem_replicate hx]
          exact hcuts i
        · rw [List.eq_of_mem_replicate hx]
          exact hcuts (r i)
      · exact hxs x hx
    have hs : cuts.sum ≤ 1 + b := by
      simpa [cuts, nsmul_eq_mul, mul_add, add_assoc] using hsum
    have hw := qualified_clock_pack hΩ hb hz hgen cuts hc hs
    simpa [cuts, w, nsmul_eq_mul, mul_add, add_assoc] using hw
  by_cases he : h % 2 = 0
  · let k := h / 2
    have hk : h = 2 * k := by dsimp [k]; omega
    have hc : (h * (N - 1) + 1) / 2 = k * (N - 1) := by
      rw [hk, Nat.mul_assoc]
      omega
    have hkr : (h : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    have hrow (i : Fin N) : (k : ℝ) * (w i + w (r i)) ≤ b := by
      have hl : (k : ℝ) * (t i + t (r i)) + ([] : List ℝ).sum ≤ 1 + b := by
        rw [hp]
        rw [hc, Nat.cast_mul, hkr] at hbudget
        simp only [List.sum_nil, add_zero]
        nlinarith only [hbudget]
      simpa using hpw k i [] (by simp) hl
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, r.sum_comp w] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hkr]
    linarith only [hsum]
  · let k := (h - 3) / 2
    have hk : h = 2 * k + 3 := by dsimp [k]; omega
    have hc : (h * (N - 1) + 1) / 2 =
        k * (N - 1) + (3 * (N - 1) + 1) / 2 := by
      conv_lhs => rw [hk, Nat.add_mul, Nat.mul_assoc]
      omega
    have hkr : (h : ℝ) = 2 * (k : ℝ) + 3 := by exact_mod_cast hk
    have hrow (i : Fin N) :
        (k : ℝ) * (w i + w (r i)) + (w i + w (s i) + w (v i)) ≤ b := by
      have hx : ∀ x ∈ [t i, t (s i), t (v i)], b ≤ x ∧ x ≤ 1 / 2 := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hcuts i
        · exact hcuts (s i)
        · exact hcuts (v i)
      have hl : (k : ℝ) * (t i + t (r i)) + [t i, t (s i), t (v i)].sum ≤ 1 + b := by
        rw [hp]
        rw [hc, Nat.cast_add, Nat.cast_mul, hkr] at hbudget
        simp only [List.sum_cons, List.sum_nil, add_zero]
        nlinarith only [hbudget, ht i]
      simpa [w, add_assoc] using hpw k i [t i, t (s i), t (v i)] hx hl
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    simp only [Finset.sum_add_distrib, r.sum_comp w, s.sum_comp w, v.sum_comp w,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hkr]
    linarith only [hsum]

/-- Claim 487 (17), with the first residual window paid by the actual
prefix capacity. The conclusion uses the same original mass. -/
theorem prefixMass_le_of_qualified_balanced_clock (hΩ : TargetAdmissible Ω ν)
    {b d : ℝ} {z : Q} (hb : 0 < b) (hbd : b ≤ d) (hd : d ≤ 1 / 2)
    (hz : b ∈ Ω z) (hgen : ν ∈ AddSubgroup.zmultiples z)
    {h : ℕ} (hh : 2 ≤ h)
    (hfirst : ∀ r ∈ Icc (0 : ℝ) b, prefixMass Ω r ≤ r / (h : ℝ))
    (hbudget : (h : ℝ) * d ≤ 1 + b *
      ((1 : ℝ) + ((h * (⌊d / b⌋₊ - 1) / 2 : ℕ) : ℝ))) :
    prefixMass Ω d ≤ d / (h : ℝ) := by
  let N := ⌊d / b⌋₊
  let r := d - (N : ℝ) * b
  have hN : 0 < N :=
    Nat.floor_pos.mpr ((le_div_iff₀ hb).mpr (by simpa using hbd))
  have hde : d = r + (N : ℝ) * b := by dsimp [r]; ring
  have hd₀ : 0 ≤ d := hb.le.trans hbd
  have hr₀ : 0 ≤ r :=
    sub_nonneg.mpr ((le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg hd₀ hb.le)))
  have hrb : r ≤ b := by
    have h := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (d / b))
    dsimp [r, N]
    linarith only [h, show ((N : ℝ) + 1) * b = (N : ℝ) * b + b by ring]
  let t (i : ℕ) : ℝ := r + (i : ℝ) * b
  have hcuts (i : Fin N) :
      b ≤ (r + b) + (i.val : ℝ) * b ∧ (r + b) + (i.val : ℝ) * b ≤ 1 / 2 := by
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    constructor
    · nlinarith only [hr₀, mul_nonneg (Nat.cast_nonneg i.val) hb.le]
    · exact (show r + b + (i.val : ℝ) * b ≤ d by
        rw [hde]
        nlinarith only [mul_le_mul_of_nonneg_right hi hb.le]).trans hd
  have hcount : h + (h * (N - 1) + 1) / 2 + h * (N - 1) / 2 = h * N := by
    have he : h * N = h * (N - 1) + h := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega
  have hcountR : (h : ℝ) + (((h * (N - 1) + 1) / 2 : ℕ) : ℝ) +
      ((h * (N - 1) / 2 : ℕ) : ℝ) = (h : ℝ) * (N : ℝ) := by
    exact_mod_cast hcount
  have hbudget' : (h : ℝ) * (r + b) +
      (((h * (N - 1) + 1) / 2 : ℕ) : ℝ) * b ≤ 1 + b := by
    change (h : ℝ) * d ≤ 1 + b * (1 + ((h * (N - 1) / 2 : ℕ) : ℝ)) at hbudget
    rw [hde] at hbudget
    nlinarith only [hbudget, congrArg (fun x : ℝ => x * b) hcountR]
  have hpack := qualified_clock_balanced_pack hΩ hb hz hgen hh hcuts hbudget'
  have hsum :
      (∑ i : Fin N, (prefixMass Ω ((r + b) + (i.val : ℝ) * b) -
        prefixMass Ω ((r + b) + (i.val : ℝ) * b - b))) =
      prefixMass Ω d - prefixMass Ω r := by
    have he (i : ℕ) : r + b + (i : ℝ) * b = t (i + 1) := by dsimp [t]; push_cast; ring
    have he' (i : ℕ) : r + b + (i : ℝ) * b - b = t i := by dsimp [t]; ring
    calc
      _ = ∑ i : Fin N, (prefixMass Ω (t (i.val + 1)) - prefixMass Ω (t i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he', he]
      _ = ∑ i ∈ Finset.range N, (prefixMass Ω (t (i + 1)) - prefixMass Ω (t i)) :=
        Fin.sum_univ_eq_sum_range (fun i => prefixMass Ω (t (i + 1)) - prefixMass Ω (t i)) N
      _ = _ := by
        rw [Finset.sum_range_sub (fun i => prefixMass Ω (t i)) N]
        simp [t, ← hde]
  rw [hsum] at hpack
  have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hhead := (le_div_iff₀ hh').mp (hfirst r ⟨hr₀, hrb⟩)
  apply (le_div_iff₀ hh').mpr
  linarith only [hpack, hhead, hde]

/-- The balanced clock budget for the original P17 anchor families. The
three-window case also covers the first three indices. -/
theorem balanced_clock_budget_of_low_anchor_of_floor {h : ℕ} (hh : 13 ≤ h)
    {d b : ℝ} (hd : d = (h : ℝ) / (((h : ℝ) - 2) * ((h : ℝ) - 1)))
    (hb : 0 < b) (hbd : b ≤ d / 2) (hNcase : 16 ≤ h ∨ 3 ≤ ⌊d / b⌋₊) :
    (h : ℝ) * d ≤ 1 + b * ((1 : ℝ) + ((h * (⌊d / b⌋₊ - 1) / 2 : ℕ) : ℝ)) := by
  let N := ⌊d / b⌋₊
  have hdpos : 0 < d := by linarith
  have hN : 2 ≤ N := (Nat.le_floor_iff (div_nonneg hdpos.le hb.le)).mpr
    ((le_div_iff₀ hb).mpr (by norm_num; linarith))
  have hbound : 3 * (N + 1) ≤ 1 + h * (N - 1) / 2 := by
    rcases hNcase with h₁ | h₂
    · have hmul := Nat.mul_le_mul_right (N - 1) h₁
      omega
    · change 3 ≤ N at h₂
      have hmul := Nat.mul_le_mul_right (N - 1) hh
      omega
  have hbound' : 3 * ((N : ℝ) + 1) ≤ 1 + ((h * (N - 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hfit := mul_le_mul_of_nonneg_left hbound' hb.le
  have hfloor := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (d / b))
  have hh' : (13 : ℝ) ≤ h := by exact_mod_cast hh
  have hden : 0 < ((h : ℝ) - 2) * ((h : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  have hcorner : ((h : ℝ) - 3) * d ≤ 1 := by
    rw [hd, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  change (h : ℝ) * d ≤ 1 + b * (1 + ((h * (N - 1) / 2 : ℕ) : ℝ))
  nlinarith only [hcorner, hfit, hfloor, hdpos]

/-- The unbounded low anchors in the low-quarter proof, §4. -/
theorem balanced_clock_budget_of_low_anchor {h : ℕ} (hh : 23 ≤ h)
    {d b : ℝ} (hd : d = (h : ℝ) / (((h : ℝ) - 2) * ((h : ℝ) - 1)))
    (hb : 0 < b) (hbd : b ≤ d / 2) :
    (h : ℝ) * d ≤ 1 + b * ((1 : ℝ) + ((h * (⌊d / b⌋₊ - 1) / 2 : ℕ) : ℝ)) :=
  balanced_clock_budget_of_low_anchor_of_floor (by omega) hd hb hbd (Or.inl (by omega))

private theorem qualified_window_le_rational (hΩ : TargetAdmissible Ω ν)
    {a t d : ℝ} {z : Q} (ha : 0 < a) (hz : a ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (hat : a ≤ t) (ht : t ≤ d) (hd : d ≤ 1 / 2) :
    prefixMass Ω t - prefixMass Ω (t - a) ≤ a * t / (1 - d) := by
  let n := ⌊1 / t⌋₊
  have ht₀ := ha.trans_le hat
  have hn : 2 ≤ n :=
    (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ ht₀).mpr (by norm_num; linarith))
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnt : (n : ℝ) * t ≤ 1 := (le_div_iff₀ ht₀).mp (Nat.floor_le (by positivity))
  have hnt' : 1 < ((n : ℝ) + 1) * t := (div_lt_iff₀ ht₀).mp (Nat.lt_floor_add_one _)
  apply (qualified_clock_tail hΩ ha hz hgen n hn hat (ht.trans hd) (by linarith)).trans
  rw [div_le_div_iff₀ hn₀ (by linarith : 0 < 1 - d)]
  have hfit : 1 - d ≤ (n : ℝ) * t := by nlinarith only [ht, hnt']
  nlinarith only [mul_le_mul_of_nonneg_left hfit ha.le]

/-- Claim 439 at a genuine qualified least positive point. This argument
uses the original windows and needs no restriction on the zero-time labels. -/
theorem prefixMass_le_envelope_of_qualified_minimum_small_time
    (hΩ : TargetAdmissible Ω ν) {a d : ℝ} {z : Q}
    (ha : LeastRoot.IsLeastPositive Ω a) (hz : a ∈ Ω z)
    (hgen : ν ∈ AddSubgroup.zmultiples z) (hd : 0 < d) (hd' : d ≤ 1 / 20) :
    prefixMass Ω d ≤ envelope d := by
  by_cases hsmall : a ≤ d / 2
  swap
  · exact prefixMass_le_envelope_of_qualifiedSingleBand hΩ hd (by linarith)
      ⟨a, z, ha, hz, hgen, by linarith⟩
  let m := ⌊d / a⌋₊
  let t (j : ℕ) := d - (j : ℝ) * a
  have hm : 2 ≤ m :=
    (Nat.le_floor_iff (div_nonneg hd.le ha.1.le)).mpr
      ((le_div_iff₀ ha.1).mpr (by norm_num; linarith))
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmle : (m : ℝ) * a ≤ d := (le_div_iff₀ ha.1).mp (Nat.floor_le (div_nonneg hd.le ha.1.le))
  have hmlt : d < ((m : ℝ) + 1) * a := (div_lt_iff₀ ha.1).mp (Nat.lt_floor_add_one _)
  have hrem : prefixMass Ω (t m) = 0 :=
    LeastRoot.mass_zero_below hΩ ha (by dsimp [t]; nlinarith only [hmlt])
  have hsum : (∑ j ∈ Finset.range m, (prefixMass Ω (t j) - prefixMass Ω (t (j + 1)))) ≤
      a * (∑ j ∈ Finset.range m, t j) / (1 - d) := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    have hjm : (j : ℝ) + 1 ≤ m := by
      exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
    have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have h := qualified_window_le_rational hΩ ha.1 hz hgen (t := t j) (d := d)
      (by dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_right hjm ha.1.le, hmle])
      (by dsimp [t]; nlinarith only [mul_nonneg hj₀ ha.1.le]) (by linarith)
    have he : t (j + 1) = t j - a := by dsimp only [t]; push_cast; ring
    rwa [he]
  have htel : (∑ j ∈ Finset.range m, (prefixMass Ω (t j) - prefixMass Ω (t (j + 1)))) =
      prefixMass Ω d := by
    have he := Finset.sum_range_sub (fun j => prefixMass Ω (t j)) m
    rw [hrem, zero_sub] at he
    have he' := congrArg Neg.neg he
    simp only [← Finset.sum_neg_distrib, neg_sub, neg_neg] at he'
    simpa [t] using he'
  have hgeom (n : ℕ) :
      (∑ j ∈ Finset.range n, t j) = (n : ℝ) * d - a * n * ((n : ℝ) - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp only [t]; push_cast; ring
  have hma : 0 ≤ a * (m : ℝ) := mul_nonneg ha.1.le (Nat.cast_nonneg _)
  have hamp : a * (m : ℝ) ≤ d := by simpa [mul_comm] using hmle
  have hsquare := (sq_le_sq₀ hma hd.le).mpr hamp
  have hnon := mul_nonneg (mul_nonneg (sq_nonneg a) (Nat.cast_nonneg m))
    (sub_nonneg.mpr hmr)
  have hA : a * ((m : ℝ) * d - a * m * ((m : ℝ) - 1) / 2) ≤ 3 * d ^ 2 / 4 := by
    nlinarith only [sq_nonneg (d - a * m), hsquare, hnon]
  rw [htel, hgeom m] at hsum
  have hB : prefixMass Ω d ≤ 3 * d ^ 2 / (4 * (1 - d)) := by
    rw [← div_div]
    exact hsum.trans (div_le_div_of_nonneg_right hA (by linarith))
  apply hB.trans ((?_ : _ ≤ d ^ 2 / ((1 + d) * (1 + 2 * d))).trans
    (Erdos361.W0SmallCutoff.rational_envelope_lower hd))
  rw [div_le_div_iff₀ (by nlinarith : 0 < 4 * (1 - d)) (by positivity)]
  have hdsq := (sq_le_sq₀ hd.le (by norm_num : (0 : ℝ) ≤ 1 / 20)).mpr hd'
  have hc : 3 * ((1 + d) * (1 + 2 * d)) ≤ 4 * (1 - d) := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg d)]

end Erdos361.Final

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.qualified_clock_balanced_pack
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.qualified_clock_first_prefix
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.qualified_clock_two_repeat
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.prefixMass_le_of_qualified_balanced_clock
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.balanced_clock_budget_of_low_anchor
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.prefixMass_le_envelope_of_qualified_minimum_small_time
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.qualified_completed_window_sum
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Final.qualified_completed_pack
