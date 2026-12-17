module
public import Shortcut.W8UP.Core2

@[expose] public section


/-! # One triple of layers

`E ⊇ X ⊇ Y` are the layers `D_i, D_{2l+1-i}, D_{3l+1-i}` of `Ω` along `σ`; the `Q`-layers of the
three families satisfy the reflection inequalities of §8.10, whence `e + f + y ≤ 3B`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource InMul relSup safe)
open CoreJiaR7Counted

namespace Shortcut.W8UP

variable {G H Q : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [AddCommGroup Q] [Fintype Q]

/-- The three-layer estimate for one index `i`. -/
theorem triple_bound {Ω : G → Set ℝ} {ν ξ : G} (hΩ : TargetAdmissible Ω ν) (hν : ν = 3 • ξ)
    (hξ2 : InMul 2 ξ) {σ : G →+ H} (hσ : Function.Surjective σ) {π : H →+ Q}
    (hπ : Function.Surjective π) {m : ℕ} (hkσ : Nat.card σ.ker = 3 ^ (m + 1))
    (hkπ : Nat.card π.ker = 3) {d B : ℝ} (hd1 : 55 / 126 < d) (hd2 : d ≤ 4 / 9)
    (hB1 : 3 / 28 ≤ B) (hB2 : d - 1 / 3 ≤ B) (hB6 : (6 * d - 1) / 16 ≤ B)
    (hbs : 2 * B < prefixMass (layer π (layer σ Ω 0) 0) d)
    (hα : π (σ ν) ∈ labels (layer π (layer σ Ω 0) 0) d)
    (hE2B : prefixMass (layer σ Ω 0) d ≤ 2 * B) (hIH : ordinarySup (σ ν) d ≤ B)
    {i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ m) :
    prefixMass (layer σ Ω (i - 1)) d + prefixMass (layer σ Ω (2 * 3 ^ m - i)) d
      + prefixMass (layer σ Ω (3 * 3 ^ m - i)) d ≤ 3 * B := by
  have hR : RelSource Ω := ⟨hΩ.nonnegative, hΩ.closed, hΩ.origin, hΩ.additive⟩
  have hd13 : (1 : ℝ) / 3 ≤ d := by linarith
  have hd12 : d ≤ 1 / 2 := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hp3 : (Nat.card π.ker).Prime := by rw [hkπ]; norm_num
  have hkσ' : Nat.card σ.ker = 3 ^ m * 3 := by rw [hkσ, pow_succ]
  -- the three families
  set E : H → Set ℝ := layer σ Ω (i - 1) with hEdef
  set X : H → Set ℝ := layer σ Ω (2 * 3 ^ m - i) with hXdef
  set Y : H → Set ℝ := layer σ Ω (3 * 3 ^ m - i) with hYdef
  set P : Q → Set ℝ := layer π (layer σ Ω 0) 0 with hPdef
  have hEc : ∀ h, IsClosed (E h) := fun h => layer_closed σ hΩ.closed _ h
  have hXc : ∀ h, IsClosed (X h) := fun h => layer_closed σ hΩ.closed _ h
  have hYc : ∀ h, IsClosed (Y h) := fun h => layer_closed σ hΩ.closed _ h
  have hEm : ∀ (j : ℕ) (q : Q), MeasurableSet (layer π E j q) := fun j =>
    layer_measurable π (fun h => (hEc h).measurableSet) j
  have hXm : ∀ (j : ℕ) (q : Q), MeasurableSet (layer π X j q) := fun j =>
    layer_measurable π (fun h => (hXc h).measurableSet) j
  have hYm : ∀ (j : ℕ) (q : Q), MeasurableSet (layer π Y j q) := fun j =>
    layer_measurable π (fun h => (hYc h).measurableSet) j
  -- inclusions
  have hXE : ∀ h, X h ⊆ E h := layer_anti σ Ω (by omega)
  have hYX : ∀ h, Y h ⊆ X h := layer_anti σ Ω (by omega)
  have hE0 : ∀ h, E h ⊆ layer σ Ω 0 h := layer_anti σ Ω (Nat.zero_le _)
  have hX0 : ∀ h, X h ⊆ layer σ Ω 0 h := layer_anti σ Ω (Nat.zero_le _)
  have hY0 : ∀ h, Y h ⊆ layer σ Ω 0 h := layer_anti σ Ω (Nat.zero_le _)
  have hEP : ∀ (j : ℕ) (q : Q), layer π E j q ⊆ P q := fun j q =>
    (layer_anti π E (Nat.zero_le j) q).trans (layer_mono_source π hE0 0 q)
  have hXP : ∀ (j : ℕ) (q : Q), layer π X j q ⊆ P q := fun j q =>
    (layer_anti π X (Nat.zero_le j) q).trans (layer_mono_source π hX0 0 q)
  have hYP : ∀ (j : ℕ) (q : Q), layer π Y j q ⊆ P q := fun j q =>
    (layer_anti π Y (Nat.zero_le j) q).trans (layer_mono_source π hY0 0 q)
  -- fibrewise absorption
  have hEE : ∀ (h h' : H) (s t : ℝ), s ∈ E h → t ∈ E h' → s + t ∈ E (h + h') :=
    fun h h' s t hs ht => layer_add_zero hΩ.additive hs (hE0 h' ht)
  have hXEa : ∀ (h h' : H) (s t : ℝ), s ∈ X h → t ∈ E h' → s + t ∈ X (h + h') :=
    fun h h' s t hs ht => layer_add_zero hΩ.additive hs (hE0 h' ht)
  have hXX : ∀ (h h' : H) (s t : ℝ), s ∈ X h → t ∈ X h' → s + t ∈ Y (h + h') :=
    fun h h' s t hs ht => sigma_kneser hΩ.additive hkσ hi1 hil hs ht
  have hYE : ∀ (h h' : H) (s t : ℝ), s ∈ Y h → t ∈ E h' →
      s + t ∈ layer σ Ω (Nat.card σ.ker - 1) (h + h') :=
    fun h h' s t hs ht => sigma_pigeon hΩ.additive hs ht (by rw [hkσ']; omega)
  have hEY : ∀ (h h' : H) (s t : ℝ), s ∈ E h → t ∈ Y h' →
      s + t ∈ layer σ Ω (Nat.card σ.ker - 1) (h + h') :=
    fun h h' s t hs ht => sigma_pigeon hΩ.additive hs ht (by rw [hkσ']; omega)
  -- masses
  have hbs0 : (0 : ℝ) ≤ prefixMass P d := CoreJia.prefixMass_nonneg _ _
  have hbE : prefixMass (layer π E 0) d ≤ prefixMass P d := prefixMass_mono_set (hEP 0) d
  have h3b : d < 3 * prefixMass P d := by linarith
  have hPrel : RelSource P := layer_rel0 (layer_rel0 hR)
  -- the layer sums
  have hsum : ∀ (S : H → Set ℝ), (∀ h, MeasurableSet (S h)) →
      prefixMass (layer π S 0) d + prefixMass (layer π S 1) d + prefixMass (layer π S 2) d
        = 3 * prefixMass S d := by
    intro S hS
    have h := exact π hπ hS d
    rw [hkπ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    push_cast at h
    linarith
  -- the pair bound
  have hPi2B : Pi d (prefixMass P d) < 2 * B := by
    unfold Pi
    rcases le_total (d - 2 * prefixMass P d) 0 with h | h
    · rw [max_eq_left h]; linarith
    · rw [max_eq_right h]; linarith
  have hpair : ∀ (j k : ℕ), 2 ≤ j + k → 0 < prefixMass (layer π E j) d →
      0 < prefixMass (layer π Y k) d →
      prefixMass (layer π E j) d + prefixMass (layer π Y k) d ≤ Pi d (prefixMass P d) := by
    intro j k hjk hj hk
    refine pair_le hPrel hd13 hd12 h3b hα (hEm j) (hYm k) (fun q t ht _ => hEP j q ht)
      (fun q t ht _ => hYP k q ht) hj hk ?_
    intro g h s t hs ht _ _
    have h1 := layer_add π hp3 hEY hs ht
    rw [show min (j + k) (Nat.card π.ker - 1) = Nat.card π.ker - 1 from
      min_eq_right (by omega)] at h1
    exact avoid_of_top hΩ h1 (by ring)
  -- the triple bound
  have htriple : 0 < prefixMass (layer π Y 0) d → 0 < prefixMass (layer π E 1) d →
      prefixMass (layer π Y 0) d + (prefixMass (layer π E 1) d + prefixMass (layer π E 1) d)
        ≤ Tr d (prefixMass P d) := by
    intro hu hx
    refine triple_le hPrel hd13 hd12 h3b hα (hYm 0) (fun q => layer_closed π hEc 1 q)
      (fun q => layer_closed π hEc 1 q) (fun q t ht _ => hYP 0 q ht) (fun q t ht _ => hEP 1 q ht)
      (fun q t ht _ => hEP 1 q ht) hu hx hx ?_
    intro g h k s t r hs ht hr _ _ _ _
    have h1 := layer_add π hp3 hEE ht hr
    rw [show min (1 + 1) (Nat.card π.ker - 1) = Nat.card π.ker - 1 from
      min_eq_right (by omega)] at h1
    have h2 := layer_add π hp3 hYE hs h1
    rw [show min (0 + (Nat.card π.ker - 1)) (Nat.card π.ker - 1) = Nat.card π.ker - 1 from
      min_eq_right (by omega)] at h2
    exact avoid_of_top hΩ h2 (by ring)
  -- the ray of the dense bottom layer
  have hray : d / 2 < prefixMass (layer π E 0) d → ∀ q : Q,
      Ici (max (2 * (d - prefixMass (layer π E 0) d)) (d / 2)) ⊆ layer π E 0 q := by
    intro hbd q
    have hmass : prefixMass (fun q => layer π E 0 q ∪ zeroPiece q) d
        = prefixMass (layer π E 0) d := prefixMass_union_zeroPiece (hEm 0) d
    have hadd : ∀ (a a' : Q) (s t : ℝ), s ∈ layer π E 0 a ∪ zeroPiece a →
        t ∈ layer π E 0 a' ∪ zeroPiece a' → s + t ∈ layer π E 0 (a + a') ∪ zeroPiece (a + a') := by
      rintro a a' s t (hs | hs) (ht | ht)
      · refine Or.inl ?_
        have h1 := layer_add π hp3 hEE hs ht
        simpa using h1
      · obtain ⟨ha', ht0⟩ := mem_zeroPiece.mp ht
        subst ha'; subst ht0
        simpa using Or.inl hs
      · obtain ⟨ha, hs0⟩ := mem_zeroPiece.mp hs
        subst ha; subst hs0
        simpa using Or.inl ht
      · obtain ⟨ha, hs0⟩ := mem_zeroPiece.mp hs
        obtain ⟨ha', ht0⟩ := mem_zeroPiece.mp ht
        subst ha; subst ha'; subst hs0; subst ht0
        refine Or.inr (mem_zeroPiece.mpr ⟨by simp, by norm_num⟩)
    have hcl : ∀ q : Q, IsClosed (layer π E 0 q ∪ zeroPiece q) := fun q =>
      (layer_closed π hEc 0 q).union (zeroPiece_closed q)
    have h0 : (0 : ℝ) ∈ layer π E 0 (0 : Q) ∪ zeroPiece (0 : Q) :=
      Or.inr (mem_zeroPiece.mpr ⟨rfl, rfl⟩)
    have hr := CoreJia.DenseConductor.ray_of_strict_half_density
      (fun q => layer π E 0 q ∪ zeroPiece q) h0 hcl hadd hd0 (by rw [hmass]; exact hbd) q
    rw [hmass] at hr
    intro t ht
    have htm := hr (Set.mem_Ici.mpr (le_trans (le_max_left _ _) (Set.mem_Ici.mp ht)))
    rcases htm with h | h
    · exact h
    · exfalso
      obtain ⟨-, ht0⟩ := mem_zeroPiece.mp h
      have : (0 : ℝ) < t := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) ht)
      linarith
  -- the window estimates against `E₀`
  have hwin : prefixMass (layer π X 0) d - prefixMass (layer π X 0) (1 - 2 * d)
      ≤ prefixMass (layer π E 0) d - prefixMass (layer π E 0) (1 - 2 * d) :=
    prefixMass_window_mono (fun q => layer_mono_source π hXE 0 q) (hXm 0) (hEm 0)
      (by linarith) (by linarith)
  have hvac : d / 2 < prefixMass (layer π E 0) d →
      mass (miss (layer π E 0) (π (σ ν)) (d + d))
        ≤ (d - (1 - (d + d))) - (prefixMass (layer π E 0) d
          - prefixMass (layer π E 0) (1 - (d + d))) := by
    intro hbd
    refine miss_window (hEm 0) (π (σ ν)) (by linarith) (by linarith) ?_ ?_ (by linarith)
      (hray hbd)
    · exact le_trans (by linarith) (le_max_right (2 * (d - prefixMass (layer π E 0) d)) (d / 2))
    · exact max_le (by linarith) (by linarith)
  have hvac1 : d / 2 < prefixMass (layer π E 0) d →
      mass (miss (layer π E 0) (π (σ ν)) ((1 - 2 * d) + (d + d)))
        ≤ (d - (1 - ((1 - 2 * d) + (d + d)))) - (prefixMass (layer π E 0) d
          - prefixMass (layer π E 0) (1 - ((1 - 2 * d) + (d + d)))) := by
    intro hbd
    refine miss_window (hEm 0) (π (σ ν)) (by linarith) (by linarith) ?_ ?_ (by linarith)
      (hray hbd)
    · exact le_trans (by linarith) (le_max_right (2 * (d - prefixMass (layer π E 0) d)) (d / 2))
    · exact max_le (by linarith) (by linarith)
  -- assemble
  refine triple_arith (b := prefixMass (layer π E 0) d) (x := prefixMass (layer π E 1) d)
    (c := prefixMass (layer π E 2) d) (A := prefixMass (layer π X 0) d)
    (z := prefixMass (layer π X 1) d) (C := prefixMass (layer π X 2) d)
    (u := prefixMass (layer π Y 0) d) (v := prefixMass (layer π Y 1) d)
    (w := prefixMass (layer π Y 2) d) (e := prefixMass E d) (f := prefixMass X d)
    (y := prefixMass Y d) (β := prefixMass (layer π X 0) (1 - 2 * d))
    hd1 hd2 hB1 hB2 hB6
    (prefixMass_mono_set (layer_succ_subset π E 1) d)
    (prefixMass_mono_set (layer_succ_subset π E 0) d)
    (prefixMass_mono_set (layer_succ_subset π X 1) d)
    (prefixMass_mono_set (layer_succ_subset π X 0) d)
    (prefixMass_mono_set (layer_succ_subset π Y 1) d)
    (prefixMass_mono_set (layer_succ_subset π Y 0) d)
    (prefixMass_mono_set (fun q => layer_mono_source π hYX 0 q) d)
    (prefixMass_mono_set (fun q => layer_mono_source π hYX 1 q) d)
    (prefixMass_mono_set (fun q => layer_mono_source π hYX 2 q) d)
    (prefixMass_mono_set (fun q => layer_mono_source π hXE 0 q) d)
    (prefixMass_mono_set (fun q => layer_mono_source π hXE 1 q) d)
    (prefixMass_mono_set (fun q => layer_mono_source π hXE 2 q) d)
    (CoreJia.prefixMass_nonneg _ _) (CoreJia.prefixMass_nonneg _ _)
    (hsum E (fun h => (hEc h).measurableSet)) (hsum X (fun h => (hXc h).measurableSet))
    (hsum Y (fun h => (hYc h).measurableSet))
    (le_trans (prefixMass_mono_set hE0 d) hE2B)
    ((middle_le_capacity hΩ hkσ hi1 hil hd0 (by linarith)).trans hIH)
    ?q1 ?q2 ?q3 ?s2 ?s3 ?sT ?r1 ?r2 ?r3 ?r4 ?r5 ?r6 ?r7 ?r8 ?r9
  case q1 => exact fun hb hw => lt_of_le_of_lt (hpair 0 2 (by omega) hb hw) hPi2B
  case q2 => exact fun hx hv => lt_of_le_of_lt (hpair 1 1 (by omega) hx hv) hPi2B
  case q3 => exact fun hc hu => lt_of_le_of_lt (hpair 2 0 (by omega) hc hu) hPi2B
  case s2 =>
    intro hbd hx hv
    have h1 := hpair 1 1 (by omega) hx hv
    have h2 : Pi d (prefixMass P d) ≤ Pi d (prefixMass (layer π E 0) d) := Pi_anti d hbE
    rw [Pi_sparse hbd] at h2
    linarith
  case s3 =>
    intro hbd hc hu
    have h1 := hpair 2 0 (by omega) hc hu
    have h2 : Pi d (prefixMass P d) ≤ Pi d (prefixMass (layer π E 0) d) := Pi_anti d hbE
    rw [Pi_sparse hbd] at h2
    linarith
  case sT =>
    intro hbd hu hx
    have h1 := htriple hu hx
    have h2 : Tr d (prefixMass P d) ≤ Tr d (prefixMass (layer π E 0) d) := Tr_anti d hbE
    rw [Tr_sparse hbd] at h2
    linarith
  case r1 =>
    intro _
    have hrefl := reflect_window (X := layer π Y 0) (Y := layer π E 0) (hYm 0) (hEm 0)
      (a := 0) (c := 1 / 3) (τ := 1 / 3) (by norm_num) (by ring) (π (σ ξ))
      (fun q s t hs ht _ _ hst => by
        obtain ⟨h₁, hh₁, hs'⟩ := (mem_layer_zero_iff _ _ _ _).mp hs
        obtain ⟨h₂, hh₂, ht'⟩ := (mem_layer_zero_iff _ _ _ _).mp ht
        refine triple_contra hΩ (hYE _ _ _ _ hs' ht') (triple_label hkπ hν ?_) (by linarith)
        rw [map_add, hh₁, hh₂]
        abel)
    have e1 : mass (fun h => layer π Y 0 h ∩ Icc 0 (1 / 3))
        = prefixMass (layer π Y 0) (1 / 3) := rfl
    have e2 : mass (fun h => layer π E 0 h ∩ Icc 0 (1 / 3))
        = prefixMass (layer π E 0) (1 / 3) := rfl
    rw [e1, e2] at hrefl
    have s1 := prefixMass_split (layer π E 0) (1 / 3) d
    have s2 := prefixMass_split (layer π Y 0) (1 / 3) d
    have w1 := window_le (layer π E 0) (a := 1 / 3) (c := d) hd13
    have w2 := window_le (layer π Y 0) (a := 1 / 3) (c := d) hd13
    linarith
  case r2 =>
    intro _
    have hrefl := reflect_window (X := layer π X 0) (Y := layer π X 0) (hXm 0) (hXm 0)
      (a := 0) (c := 1 / 3) (τ := 1 / 3) (by norm_num) (by ring) (π (σ ξ))
      (fun q s t hs ht _ _ hst => by
        obtain ⟨h₁, hh₁, hs'⟩ := (mem_layer_zero_iff _ _ _ _).mp hs
        obtain ⟨h₂, hh₂, ht'⟩ := (mem_layer_zero_iff _ _ _ _).mp ht
        have hfull := sigma_triple hΩ.additive hkσ hi1 hil hs' ht' hs'
        have h2 := layer_add_zero hΩ.additive hfull (hX0 h₂ ht')
        have h3 := layer_add_zero hΩ.additive h2 (hX0 h₁ hs')
        have h4 := layer_add_zero hΩ.additive h3 (hX0 h₂ ht')
        have hlab : h₁ + (h₂ + h₁) + h₂ + h₁ + h₂ = σ ν := by
          rw [← triple_label hkπ hν (show π (h₁ + h₂) = π (σ ξ) by rw [map_add, hh₁, hh₂]; abel)]
          abel
        have hval : s + (t + s) + t + s + t = 1 := by linarith
        rw [hlab, hval] at h4
        exact hΩ.avoids (layer_top_all h4 ν rfl))
    have e1 : mass (fun h => layer π X 0 h ∩ Icc 0 (1 / 3))
        = prefixMass (layer π X 0) (1 / 3) := rfl
    rw [e1] at hrefl
    have s1 := prefixMass_split (layer π X 0) (1 / 3) d
    have w1 := window_le (layer π X 0) (a := 1 / 3) (c := d) hd13
    linarith
  case r3 =>
    intro _
    have := beta_third hΩ hν hξ2 hσ hkπ hkσ hi1 hil (w := 1 - 2 * d) (by linarith) (by linarith)
    linarith
  case r4 =>
    intro hbd hu hx
    have h1 := htriple hu hx
    rw [Tr_dense (le_trans (by linarith) hbE)] at h1
    linarith
  case r5 =>
    intro hbd hu hc
    have h1 := hpair 2 0 (by omega) hc hu
    rw [Pi_dense (le_trans (by linarith) hbE)] at h1
    linarith
  case r6 =>
    intro hbd hx hv
    have h1 := hpair 1 1 (by omega) hx hv
    rw [Pi_dense (le_trans (by linarith) hbE)] at h1
    linarith
  case r7 =>
    intro hbd hz
    have hmiss := two_miss (C := layer π E 0) (U := layer π X 1) (W := layer π X 1)
      (hEm 0) (hXm 1) (hXm 1) (α := π (σ ν)) (a := d) (b := d) hz hz ?_
    · have h2 := hvac hbd
      have e : (1 : ℝ) - (d + d) = 1 - 2 * d := by ring
      rw [e] at h2
      linarith
    · intro g h s t hs ht _ _ _
      have h1 := layer_add π hp3 hXX hs ht
      rw [show min (1 + 1) (Nat.card π.ker - 1) = Nat.card π.ker - 1 from
        min_eq_right (by omega)] at h1
      exact avoid_E hΩ hYE h1 (by ring)
  case r8 =>
    intro hbd hβ hz hx
    have hmiss := three_miss (C := layer π E 0) (U := layer π X 0) (V := layer π X 1)
      (W := layer π E 1) (hEm 0) (hXm 0) (fun q => layer_closed π hXc 1 q)
      (fun q => layer_closed π hEc 1 q) (α := π (σ ν)) (a := 1 - 2 * d) (b := d) (c := d)
      hβ hz hx ?_
    · have h2 := hvac1 hbd
      have e : (1 : ℝ) - ((1 - 2 * d) + (d + d)) = 0 := by ring
      rw [e, prefixMass_zero] at h2
      linarith
    · intro g h k s t r hs ht hr _ _ _ _
      have h1 := layer_add π hp3 hXEa ht hr
      rw [show min (1 + 1) (Nat.card π.ker - 1) = Nat.card π.ker - 1 from
        min_eq_right (by omega)] at h1
      have h2 := layer_add π hp3 hXX hs h1
      rw [show min (0 + (Nat.card π.ker - 1)) (Nat.card π.ker - 1) = Nat.card π.ker - 1 from
        min_eq_right (by omega)] at h2
      exact avoid_E hΩ hYE h2 (by ring)
  case r9 =>
    intro hbd hx hv
    have hmiss := two_miss (C := layer π E 0) (U := layer π E 1) (W := layer π Y 1)
      (hEm 0) (hEm 1) (hYm 1) (α := π (σ ν)) (a := d) (b := d) hx hv ?_
    · have h2 := hvac hbd
      have e : (1 : ℝ) - (d + d) = 1 - 2 * d := by ring
      rw [e] at h2
      linarith
    · intro g h s t hs ht _ _ _
      have h1 := layer_add π hp3 hEY hs ht
      rw [show min (1 + 1) (Nat.card π.ker - 1) = Nat.card π.ker - 1 from
        min_eq_right (by omega)] at h1
      exact fun hc => avoid_of_top hΩ h1 (by ring) (hEP 0 _ hc)

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.triple_bound
