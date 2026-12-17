module
public import CoreJiaR7DenseRows
public import W0Lean.CentralFilling

@[expose] public section


/-!
# G44G45 shortcut: the rows (T) and (T0) (round 2, G44/G45 §4)

Dense case `L₀ > d/2`, `d ≤ 1/2`. Let `U = layer S₁ i`, `Z = layer S₂ j` be counted layers with
`S₁ + S₁ ⊆ S₁`, `S₁ + S₂ ⊆ J` (safe ideal) and `n i + j ≥ p - 1`, `n ≥ 2`; `u, z` their masses
on `[0,d]`. Then (unnormalised form of (T))

  `z ≤ max 0 (2d - 2L₀ - n u) + max 0 ((n+1) d - 1 - n u)`,

and if `S₁ ⊆ J`, `n i ≥ p - 1` (T0): `n u ≤ max (2d - 2L₀) (n d - 1)`.

Proof (paper): the dense conductor (`conductor`, 8.23) puts every top safe point after
`K = 1 - 2(d - L₀)` (`top_time`), so `n a + σ ≥ K` for the time infima `a, σ`. For an actual point
`v` of `Z`, the `n`-fold sums of `U` miss `(1 - v, πη - g)` (else `1 ∈ A_{p-1}` at the target,
`top_hole` + `C0_origin`). Central filling (`Erdos361.W0CentralFilling.dense_symmetric_sums`, Lemma
4.42) centred at `(1-v)/n` gives `n u ≤ max (1 - v - n a, n d - 1 + v)`, so every `v` lies in
`[σ, σ + 2d - 2L₀ - n u] ∪ [1 - n d + n u, d]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Set MeasureTheory
open Erdos361.W0Contract

namespace Shortcut.G44G45
open CoreJiaR7Counted Erdos361.W0MeasuredFibers Erdos361.W0CentralFilling

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {η : G} {d : ℝ}

/-! ## Mass in a window as an integral of the density -/

theorem prefixMass_const_family (Y : Set ℝ) (d : ℝ) :
    prefixMass (fun _ : H => Y) d = intervalMass Y d := by
  have : Nonempty H := ⟨0⟩
  unfold prefixMass
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem prefixMass_zero_of_sub_point {X : H → Set ℝ} {lo : ℝ} (h : ∀ q, X q ∩ Icc 0 lo ⊆ {lo}) :
    prefixMass X lo = 0 := by
  unfold prefixMass intervalMass
  have hz : ∀ q : H, (volume (X q ∩ Icc 0 lo)).toReal = 0 := fun q => by
    rw [measure_mono_null (h q) (measure_singleton lo)]; rfl
  simp [hz]

/-- If `X ∩ [0,hi] ⊆ [lo,hi]` with `0 ≤ lo` and `a ≤ lo`, `hi ≤ b`, then the mass of `X` up to
`hi` is at most the integral of the density of `X ∩ [0,hi]` over `[a,b]`. -/
theorem mass_le_integral {X : H → Set ℝ} (hm : ∀ q, MeasurableSet (X q)) {lo hi a b : ℝ}
    (h0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hsub : ∀ q, X q ∩ Icc 0 hi ⊆ Icc lo hi) (ha : a ≤ lo)
    (hb : hi ≤ b) :
    prefixMass X hi ≤ ∫ t in a..b, density (fun q => X q ∩ Icc 0 hi) t := by
  set Y : H → Set ℝ := fun q => X q ∩ Icc 0 hi with hY
  have hYm : ∀ q, MeasurableSet (Y q) := fun q => (hm q).inter measurableSet_Icc
  have e1 : prefixMass X hi = prefixMass Y hi := (prefixMass_inter_Icc X hi).symm
  have e2 : prefixMass Y hi = ∫ t in (0 : ℝ)..hi, density Y t :=
    (integral_eq_prefix hYm (h0.trans hlohi)).symm
  have e3 : (∫ t in (0 : ℝ)..lo, density Y t) = 0 := by
    rw [integral_eq_prefix hYm h0]
    apply prefixMass_zero_of_sub_point
    intro q t ht
    have h1 := hsub q ht.1
    exact le_antisymm ht.2.2 h1.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable hYm 0 lo) (density_integrable hYm lo hi)
  have hmono : (∫ t in lo..hi, density Y t) ≤ ∫ t in a..b, density Y t :=
    intervalIntegral.integral_mono_interval ha hlohi hb
      (Filter.Eventually.of_forall (fun t => density_nonneg Y t)) (density_integrable hYm a b)
  rw [e1, e2, ← hsplit, e3, zero_add]
  exact hmono

/-! ## Sums of `n` points of a layer -/

theorem sums_layer {S : G → Set ℝ} (hp : (Nat.card π.ker).Prime)
    (hadd : ∀ g g' s u, s ∈ S g → u ∈ S g' → s + u ∈ S (g + g')) {i : ℕ} {c : ℝ} :
    ∀ k : ℕ, 1 ≤ k → ∀ {x : ℝ × H},
      x ∈ sums (fun q => {t | t + c ∈ layer π S i q ∩ Icc 0 d}) k →
      x.1 + k * c ∈ layer π S (min (k * i) (Nat.card π.ker - 1)) x.2 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro x hx
    obtain ⟨y, hy, x', hx', rfl⟩ := hx
    have hy' : y.1 + c ∈ layer π S i y.2 := hy.1
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hx0 : x' = 0 := hx'
      subst hx0
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero,
        Nat.cast_one, one_mul, zero_add]
      exact layer_anti π S (min_le_left _ _) _ hy'
    · have h2 := ih hk0 hx'
      have h3 := layer_add π hp hadd hy' h2
      have hlev : min (i + min (k * i) (Nat.card π.ker - 1)) (Nat.card π.ker - 1) =
          min ((k + 1) * i) (Nat.card π.ker - 1) := by
        rw [Nat.succ_mul]; omega
      rw [hlev] at h3
      simp only [Prod.fst_add, Prod.snd_add]
      convert h3 using 1
      push_cast; ring

theorem nsmul_layer {S : G → Set ℝ} (hp : (Nat.card π.ker).Prime)
    (hadd : ∀ g g' s u, s ∈ S g → u ∈ S g' → s + u ∈ S (g + g')) {i : ℕ} {t : ℝ} {q : H}
    (ht : t ∈ layer π S i q) :
    ∀ k : ℕ, 1 ≤ k → k * t ∈ layer π S (min (k * i) (Nat.card π.ker - 1)) (k • q) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [zero_add, Nat.cast_one, one_mul, one_smul]
      exact layer_anti π S (min_le_left _ _) _ ht
    · have h3 := layer_add π hp hadd ht (ih hk0)
      have hlev : min (i + min (k * i) (Nat.card π.ker - 1)) (Nat.card π.ker - 1) =
          min ((k + 1) * i) (Nat.card π.ker - 1) := by
        rw [Nat.succ_mul]; omega
      rw [hlev] at h3
      have e1 : ((k + 1 : ℕ) : ℝ) * t = t + k * t := by push_cast; ring
      have e2 : (k + 1) • q = q + k • q := by rw [succ_nsmul, add_comm]
      rw [e1, e2]; exact h3

/-! ## Central filling for a layer -/

/-- **Central filling for a counted layer.** If `U ∩ [0,d] ⊆ [A, d]` (`0 ≤ A ≤ d`) and the
`n`-fold sums of `U ∩ [0,d]` miss `(n c, q₀)`, then `u ≤ max (c - A) (d - c)`. -/
theorem center_bound {S : G → Set ℝ} (hp : (Nat.card π.ker).Prime) (hm : ∀ g, MeasurableSet (S g))
    (hadd : ∀ g g' s u, s ∈ S g → u ∈ S g' → s + u ∈ S (g + g')) {i n : ℕ} (hn : 2 ≤ n)
    {A c : ℝ} (hA0 : 0 ≤ A) (hAd : A ≤ d) (hsub : ∀ q, layer π S i q ∩ Icc 0 d ⊆ Icc A d)
    {q₀ : H} (hno : (n : ℝ) * c ∉ layer π S (min (n * i) (Nat.card π.ker - 1)) q₀) :
    prefixMass (layer π S i) d ≤ max (c - A) (d - c) := by
  set R := max (c - A) (d - c) with hR
  have hR0 : 0 ≤ R := by
    rcases le_total c A with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_left _ _)
  by_contra hlt
  push Not at hlt
  set B : H → Set ℝ := fun q => {t | t + c ∈ layer π S i q ∩ Icc 0 d} with hB
  have hYm : ∀ q, MeasurableSet (layer π S i q ∩ Icc 0 d) :=
    fun q => (layer_measurable π hm i q).inter measurableSet_Icc
  have hBm : ∀ q, MeasurableSet (B q) := fun q => (hYm q).preimage (measurable_id.add_const c)
  have hdens : ∀ t, density B t = density (fun q => layer π S i q ∩ Icc 0 d) (t + c) := by
    intro t; rfl
  have hint : (∫ t in -R..R, density B t) =
      ∫ t in (-R + c)..(R + c), density (fun q => layer π S i q ∩ Icc 0 d) t := by
    simp_rw [hdens]
    exact intervalIntegral.integral_comp_add_right _ c
  have hmass := mass_le_integral (X := layer π S i) (layer_measurable π hm i) hA0 hAd hsub
    (a := -R + c) (b := R + c) (by rw [hR]; linarith [le_max_left (c - A) (d - c)])
    (by rw [hR]; linarith [le_max_right (c - A) (d - c)])
  have hlarge : R < ∫ t in -R..R, density B t := by rw [hint]; linarith
  have hs := dense_symmetric_sums hBm hR0 hlarge n hn q₀
  have := sums_layer (d := d) hp hadd n (by omega) hs
  simp only [zero_add] at this
  exact hno this

/-! ## (T) and (T0) -/

theorem top_point (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd0 : 0 < d)
    (hdense : d / 2 < L π M d 0) {S₁ S₂ : G → Set ℝ}
    (h12 : ∀ g g' s u, s ∈ S₁ g → u ∈ S₂ g' → s + u ∈ CoreJiaR7.safe M η (g + g'))
    {a j : ℕ} (htop : Nat.card π.ker - 1 ≤ a + j) {q g : H} {s v : ℝ}
    (hs : s ∈ layer π S₁ a q) (hv : v ∈ layer π S₂ j g) :
    1 - 2 * (d - L π M d 0) < s + v := by
  have h := layer_add π hp h12 hs hv
  rw [show min (a + j) (Nat.card π.ker - 1) = Nat.card π.ker - 1 by omega] at h
  have := top_time (η := η) (conductor hM hp hd0 hdense) h
  linarith

theorem no_target (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) {S₁ S₂ : G → Set ℝ}
    (h12 : ∀ g g' s u, s ∈ S₁ g → u ∈ S₂ g' → s + u ∈ CoreJiaR7.safe M η (g + g'))
    {a j : ℕ} (htop : Nat.card π.ker - 1 ≤ a + j) {g : H} {s v : ℝ}
    (hv : v ∈ layer π S₂ j g) (hsv : s + v = 1) :
    s ∉ layer π S₁ a (π η - g) := by
  intro hs
  have h := layer_add π hp h12 hs hv
  rw [show min (a + j) (Nat.card π.ker - 1) = Nat.card π.ker - 1 by omega, hsv,
    sub_add_cancel] at h
  have := top_hole h
  rw [sub_self, sub_self] at this
  exact this (C0_origin hM)

/-- **(T)**, unnormalised. -/
theorem rowT (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd0 : 0 < d)
    (hdense : d / 2 < L π M d 0) {S₁ S₂ : G → Set ℝ}
    (hm₁ : ∀ g, MeasurableSet (S₁ g))
    (h11 : ∀ g g' s u, s ∈ S₁ g → u ∈ S₁ g' → s + u ∈ S₁ (g + g'))
    (h12 : ∀ g g' s u, s ∈ S₁ g → u ∈ S₂ g' → s + u ∈ CoreJiaR7.safe M η (g + g'))
    {i j n : ℕ} (hn : 2 ≤ n) (htop : Nat.card π.ker - 1 ≤ n * i + j)
    (hu : 0 < prefixMass (layer π S₁ i) d) :
    prefixMass (layer π S₂ j) d ≤
      max 0 (2 * d - 2 * L π M d 0 - n * prefixMass (layer π S₁ i) d) +
      max 0 ((n + 1) * d - 1 - n * prefixMass (layer π S₁ i) d) := by
  have : Nonempty H := ⟨0⟩
  set u := prefixMass (layer π S₁ i) d with hu_def
  set L0 := L π M d 0 with hL0
  set K := 1 - 2 * (d - L0) with hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℕ) ≤ n := by omega
  have hL0d : L0 ≤ d := boxL hd0.le 0
  have hRHS : 0 ≤ max 0 (2 * d - 2 * L0 - n * u) + max 0 ((n + 1) * d - 1 - n * u) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  by_cases hz : prefixMass (layer π S₂ j) d = 0
  · rw [hz]; exact hRHS
  have hzpos : 0 < prefixMass (layer π S₂ j) d :=
    lt_of_le_of_ne (CoreJia.prefixMass_nonneg _ _) (Ne.symm hz)
  -- the time infimum of `Z` on `[0,d]`
  set Zt : Set ℝ := {v | ∃ g, v ∈ layer π S₂ j g ∧ v ∈ Icc 0 d} with hZt
  obtain ⟨g₀, v₀, hv₀, hv₀d⟩ := exists_point_of_pos hzpos
  have hZne : Zt.Nonempty := ⟨v₀, g₀, hv₀, hv₀d⟩
  have hZbdd : BddBelow Zt := ⟨0, fun v hv => by obtain ⟨_, _, h⟩ := hv; exact h.1⟩
  set σ := sInf Zt with hσ
  have hσ0 : 0 ≤ σ := le_csInf hZne (fun v hv => by obtain ⟨_, _, h⟩ := hv; exact h.1)
  have hσd : σ ≤ d := (csInf_le hZbdd ⟨g₀, hv₀, hv₀d⟩).trans hv₀d.2
  -- full ray: `n t + σ ≥ K` for every point `t` of `U`
  have hray : ∀ q t, t ∈ layer π S₁ i q → (K - σ) / n ≤ t := by
    intro q t ht
    have hall : ∀ v ∈ Zt, K - n * t ≤ v := by
      rintro v ⟨g, hv, _⟩
      have h1 := nsmul_layer (π := π) hp h11 ht n hn1
      have := top_point (η := η) hM hp hd0 hdense h12
        (show Nat.card π.ker - 1 ≤ min (n * i) (Nat.card π.ker - 1) + j by omega) h1 hv
      linarith
    have := le_csInf hZne hall
    rw [div_le_iff₀ hn0]; linarith
  set A := max ((K - σ) / n) 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  obtain ⟨q₁, t₁, ht₁, ht₁d⟩ := exists_point_of_pos hu
  have hAd : A ≤ d := max_le ((hray q₁ t₁ ht₁).trans ht₁d.2) hd0.le
  have hsub : ∀ q, layer π S₁ i q ∩ Icc 0 d ⊆ Icc A d := fun q t ht =>
    ⟨max_le (hray q t ht.1) ht.2.1, ht.2.2⟩
  -- every point of `Z` lies in two short intervals
  have hpt : ∀ g v, v ∈ layer π S₂ j g → v ∈ Icc 0 d →
      v ∈ Icc σ (σ + (2 * d - 2 * L0 - n * u)) ∪ Icc (1 - n * d + n * u) d := by
    intro g v hv hvd
    have hσv : σ ≤ v := csInf_le hZbdd ⟨g, hv, hvd⟩
    have hb := center_bound (π := π) (d := d) hp hm₁ h11 hn hA0 hAd hsub
      (c := (1 - v) / n) (q₀ := π η - g) (by
        rw [show (n : ℝ) * ((1 - v) / n) = 1 - v by field_simp]
        exact no_target (η := η) hM hp h12
          (show Nat.card π.ker - 1 ≤ min (n * i) (Nat.card π.ker - 1) + j by omega) hv
          (by ring))
    have hAK : (K - σ) / n ≤ A := le_max_left _ _
    have hAK' : K - σ ≤ n * A := by rw [div_le_iff₀ hn0] at hAK; linarith
    rcases le_total (d - (1 - v) / n) ((1 - v) / n - A) with h | h
    · rw [max_eq_left h] at hb
      left
      refine ⟨hσv, ?_⟩
      have : n * u ≤ n * ((1 - v) / n - A) := mul_le_mul_of_nonneg_left hb hn0.le
      rw [mul_sub, show (n : ℝ) * ((1 - v) / n) = 1 - v by field_simp] at this
      rw [hK] at hAK'
      linarith
    · rw [max_eq_right h] at hb
      right
      refine ⟨?_, hvd.2⟩
      have : n * u ≤ n * (d - (1 - v) / n) := mul_le_mul_of_nonneg_left hb hn0.le
      rw [mul_sub, show (n : ℝ) * ((1 - v) / n) = 1 - v by field_simp] at this
      linarith
  -- the mass bound
  set Y : Set ℝ := Icc σ (σ + (2 * d - 2 * L0 - n * u)) ∪ Icc (1 - n * d + n * u) d with hY
  have h1 : prefixMass (layer π S₂ j) d ≤ prefixMass (fun _ : H => Y) d := by
    rw [← prefixMass_inter_Icc (layer π S₂ j) d]
    exact prefixMass_mono_set (X := fun g => layer π S₂ j g ∩ Icc 0 d) (Y := fun _ => Y)
      (fun g v (hv : v ∈ layer π S₂ j g ∩ Icc 0 d) => hpt g v hv.1 hv.2) d
  rw [prefixMass_const_family] at h1
  have h2 : intervalMass Y d ≤ max 0 (2 * d - 2 * L0 - n * u) + max 0 ((n + 1) * d - 1 - n * u) := by
    unfold intervalMass
    have hle : volume (Y ∩ Icc 0 d) ≤
        volume (Icc σ (σ + (2 * d - 2 * L0 - n * u))) + volume (Icc (1 - n * d + n * u) d) :=
      (measure_mono inter_subset_left).trans (measure_union_le _ _)
    have hfin : volume (Icc σ (σ + (2 * d - 2 * L0 - n * u))) +
        volume (Icc (1 - n * d + n * u) d) ≠ ⊤ := by simp [Real.volume_Icc]
    have := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_add (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]),
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at this
    have e1 : σ + (2 * d - 2 * L0 - n * u) - σ = 2 * d - 2 * L0 - n * u := by ring
    have e2 : d - (1 - n * d + n * u) = (n + 1) * d - 1 - n * u := by ring
    rw [e1, e2, max_comm (2 * d - 2 * L0 - n * u) 0, max_comm ((n + 1) * d - 1 - n * u) 0] at this
    exact this
  linarith

/-- **(T0)**, unnormalised: `n` copies of a safe layer already reach the top. -/
theorem rowT0 (hM : CoreJiaR7.RelSource M) (hp : (Nat.card π.ker).Prime) (hd0 : 0 < d)
    (hdense : d / 2 < L π M d 0) {i n : ℕ} (hn : 2 ≤ n) (htop : Nat.card π.ker - 1 ≤ n * i)
    (hu : 0 < V π M η d i) :
    n * V π M η d i ≤ max (2 * d - 2 * L π M d 0) (n * d - 1) := by
  set S := CoreJiaR7.safe M η with hS
  have hm : ∀ g, MeasurableSet (S g) := safe_measurable hM
  have hadd : ∀ g g' s u, s ∈ S g → u ∈ S g' → s + u ∈ S (g + g') := fun g g' s u hs hu =>
    CoreJiaR7.safe_add hM hs (CoreJiaR7.safe_subset M η g' hu)
  set u := V π M η d i with hu_def
  set K := 1 - 2 * (d - L π M d 0) with hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlev : min (n * i) (Nat.card π.ker - 1) = Nat.card π.ker - 1 := by omega
  have hray : ∀ q t, t ∈ layer π S i q → K / n ≤ t := by
    intro q t ht
    have h1 := nsmul_layer (π := π) hp hadd ht n (by omega)
    rw [hlev] at h1
    have := top_time (η := η) (conductor hM hp hd0 hdense) h1
    rw [div_le_iff₀ hn0]; linarith
  set A := max (K / n) 0 with hA
  obtain ⟨q₁, t₁, ht₁, ht₁d⟩ := exists_point_of_pos hu
  have hAd : A ≤ d := max_le ((hray q₁ t₁ ht₁).trans ht₁d.2) hd0.le
  have hsub : ∀ q, layer π S i q ∩ Icc 0 d ⊆ Icc A d := fun q t ht =>
    ⟨max_le (hray q t ht.1) ht.2.1, ht.2.2⟩
  have hb := center_bound (π := π) (d := d) hp hm hadd hn (le_max_right _ _) hAd hsub
    (c := 1 / n) (q₀ := π η) (by
      rw [show (n : ℝ) * (1 / n) = 1 by field_simp, hlev]
      intro h
      have := top_hole h
      rw [sub_self, sub_self] at this
      exact this (C0_origin hM))
  have hAK : K / n ≤ A := le_max_left _ _
  have hAK' : K ≤ n * A := by rw [div_le_iff₀ hn0] at hAK; linarith
  have e : (n : ℝ) * (1 / n) = 1 := by field_simp
  rcases le_total (d - 1 / n) (1 / n - A) with h | h
  · rw [max_eq_left h] at hb
    have : n * u ≤ n * (1 / n - A) := mul_le_mul_of_nonneg_left hb hn0.le
    rw [mul_sub, e] at this
    exact this.trans (by rw [hK] at hAK'; exact le_max_of_le_left (by linarith))
  · rw [max_eq_right h] at hb
    have : n * u ≤ n * (d - 1 / n) := mul_le_mul_of_nonneg_left hb hn0.le
    rw [mul_sub, e] at this
    exact le_max_of_le_right this

end Shortcut.G44G45
