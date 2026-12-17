module
public import Shortcut.W8LOW.Low.Lift
public import Shortcut.W8LOW.Low.Slope
public import W0Lean.EnvelopeLower
public import CoreJia.ScalarCandidates

@[expose] public section


/-!
# Normalisation inputs of `prop:cj-unirec` (part 1: generic tools)

* lower bounds for `S(d) = envelope d` (eq:cj-Slow, eq:cj-unirec-S) from `W0EnvelopeLower.intervals_le_envelope`;
* `bound(X) ≥ S(d)` (lem:cj-compare (iv), `CoreJia.Ordinary.envelope_le_ordinarySup`) and `bound(X) ≥ P_ℓ(d)`;
* the score of a model is the mass of its grade lift (`prefixMass_lift`);
* telescoping `Σ_{i<⌊U⌋} w(d-ia) = F(d)/a` for `U ≥ d/a`;
* the generic normalisation (choice of `U`) of the proof of `prop:cj-unirec`.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Finset
open scoped BigOperators

namespace Shortcut.W8LOW.Low
open CoreJia Erdos361.Final Erdos361.W0Contract

/-! ### envelope lower bounds -/

theorem env_ge_one (k j : ℕ) {L U d : ℝ} (h0 : 0 ≤ L) (hL : ((j : ℝ) + 1) / ((k : ℝ) + 2) ≤ L) (hLU : L ≤ U)
    (hU : U ≤ ((j : ℝ) + 1) / ((k : ℝ) + 1)) (hUd : U ≤ d) : U - L ≤ envelope d := by
  have hd : 0 ≤ d := h0.trans (hLU.trans hUd)
  have := Erdos361.W0EnvelopeLower.intervals_le_envelope (n := 1) k hd (fun _ => L) (fun _ => U)
    (fun _ => h0) (fun _ => hLU) (fun _ => hUd)
    (fun _ => fun t ht => Set.mem_iUnion.mpr ⟨j, ⟨lt_of_le_of_lt hL ht.1, lt_of_lt_of_le ht.2 hU⟩⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  simpa using this

theorem env_ge_two (k j₀ j₁ : ℕ) {L₀ U₀ L₁ U₁ d : ℝ} (h0 : 0 ≤ L₀)
    (hL₀ : ((j₀ : ℝ) + 1) / ((k : ℝ) + 2) ≤ L₀) (hLU₀ : L₀ ≤ U₀) (hU₀ : U₀ ≤ ((j₀ : ℝ) + 1) / ((k : ℝ) + 1))
    (h01 : U₀ ≤ L₁)
    (hL₁ : ((j₁ : ℝ) + 1) / ((k : ℝ) + 2) ≤ L₁) (hLU₁ : L₁ ≤ U₁) (hU₁ : U₁ ≤ ((j₁ : ℝ) + 1) / ((k : ℝ) + 1))
    (hUd : U₁ ≤ d) : (U₀ - L₀) + (U₁ - L₁) ≤ envelope d := by
  have hd : 0 ≤ d := h0.trans (hLU₀.trans (h01.trans (hLU₁.trans hUd)))
  have := Erdos361.W0EnvelopeLower.intervals_le_envelope (n := 2) k hd ![L₀, L₁] ![U₀, U₁]
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by
      intro i
      fin_cases i
      · intro t ht
        exact Set.mem_iUnion.mpr ⟨j₀, ⟨lt_of_le_of_lt hL₀ ht.1, lt_of_lt_of_le ht.2 hU₀⟩⟩
      · intro t ht
        exact Set.mem_iUnion.mpr ⟨j₁, ⟨lt_of_le_of_lt hL₁ ht.1, lt_of_lt_of_le ht.2 hU₁⟩⟩)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        exact Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
          Matrix.cons_val_zero]
        exact Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.1, h2.2]
      · exact absurd rfl hij)
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at this
  linarith

/-- eq:cj-Slow, second branch: `1/(N+1) ≤ d ≤ 1/N ⇒ d - 1/(N+1) ≤ S(d)` -/
theorem env_ge_gap {N : ℕ} (hN : 1 ≤ N) {d : ℝ} (h1 : 1 / ((N : ℝ) + 1) ≤ d) (h2 : d ≤ 1 / (N : ℝ)) :
    d - 1 / ((N : ℝ) + 1) ≤ envelope d := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  push_cast at h1 h2 ⊢
  refine env_ge_one k 0 (by positivity) ?_ h1 ?_ le_rfl
  · norm_num; ring_nf; exact le_rfl
  · norm_num; ring_nf at h2 ⊢; linarith

/-- eq:cj-Slow, first branch: `1/(N+1) ≤ d ⇒ 1/((N+1)(N+2)) ≤ S(d)` -/
theorem env_ge_band (N : ℕ) {d : ℝ} (h1 : 1 / ((N : ℝ) + 1) ≤ d) :
    1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤ envelope d := by
  have := env_ge_one N 0 (L := 1 / ((N : ℝ) + 2)) (U := 1 / ((N : ℝ) + 1)) (by positivity)
    (by norm_num) (by gcongr; linarith) (by norm_num) h1
  have he : 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) = 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    field_simp; ring
  linarith

/-- eq:cj-unirec-S, second branch (`γ_6`): `1/4 ≤ d ⇒ min(d,2/7) - 13/56 ≤ S(d)` -/
theorem env_ge_U7 {d : ℝ} (h1 : 1 / 4 ≤ d) : min d (2 / 7) - 13 / 56 ≤ envelope d := by
  have := env_ge_two 6 0 1 (L₀ := 1 / 8) (U₀ := 1 / 7) (L₁ := 1 / 4) (U₁ := min d (2 / 7)) (d := d)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (le_min h1 (by norm_num)) (by norm_num [min_le_right]) (min_le_left _ _)
  have h : (1 / 7 - 1 / 8 : ℝ) + (min d (2 / 7) - 1 / 4) = min d (2 / 7) - 13 / 56 := by ring
  linarith

/-! ### `bound(X)` from below -/

variable {q ℓ : ℕ} [NeZero q]

theorem env_le_bound (X : Model q ℓ) : envelope X.d ≤ X.bound :=
  (CoreJia.Ordinary.envelope_le_ordinarySup X.eta X.positive.le).trans (le_max_right _ _)

theorem stair_le_bound (X : Model q ℓ) : stair ℓ X.d ≤ X.bound := le_max_left _ _

/-- `P_ℓ(d) ≥ (j d - (0+1+…+(j-1))/(ℓ-1))/ℓ` for `j ≤ ℓ - 1`: keep the first `j` terms -/
theorem stair_ge (ℓ j : ℕ) (hj : j ≤ ℓ - 1) (hℓ : 0 < ℓ) (d : ℝ) :
    (∑ i ∈ range j, (d - (i : ℝ) / (ℓ - 1 : ℕ))) / ℓ ≤ stair ℓ d := by
  unfold stair
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  apply div_le_div_of_nonneg_right _ hℓR.le
  calc (∑ i ∈ range j, (d - (i : ℝ) / (ℓ - 1 : ℕ)))
      ≤ ∑ i ∈ range j, max 0 (d - (i : ℝ) / (ℓ - 1 : ℕ)) :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
    _ ≤ ∑ i ∈ range (ℓ - 1), max 0 (d - (i : ℝ) / (ℓ - 1 : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
          fun i _ _ => le_max_left _ _

/-! ### score = mass of the grade lift -/

theorem prefixMass_lift [NeZero ℓ] (X : Model q ℓ) (d : ℝ) : prefixMass (lift X) d = X.score d := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by have := X.large; omega⟩
  subst hn
  unfold Model.score layerMass lift
  simp only [prefixMass, Nat.add_sub_cancel]
  rw [Fintype.sum_prod_type_right]
  have hsum : ∀ f : ℕ → ℝ, ∑ i : ZMod (n + 1), f i.val = ∑ i ∈ Finset.range (n + 1), f i := by
    intro f
    exact Fin.sum_univ_eq_sum_range f (n + 1)
  rw [hsum (fun i => ∑ g : ZMod q, intervalMass (X.layers i g) d)]
  have hq : (Fintype.card (ZMod q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hl : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_prod, ZMod.card, ZMod.card, ← Finset.sum_div]
  push_cast
  field_simp

/-! ### telescoping -/

section Tele
variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν : Q} {a : ℝ}

theorem sum_aw (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (d : ℝ) (n : ℕ) :
    ∑ i ∈ range n, a * wq Ω a (a * (d / a - i)) = prefixMass Ω d - prefixMass Ω (d - n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, aw_eq hΩ ha]
    have h1 : a * (d / a - n) = d - n * a := by field_simp
    rw [h1]
    push_cast
    ring_nf

/-- `Σ_{i<⌊U⌋} w(d-ia) = F(d)/a` when `U ≥ d/a` -/
theorem sum_wq_eq (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hleast : ∀ g x, x ∈ Ω g → 0 < x → a ≤ x)
    {d U : ℝ} (hd : 0 ≤ d) (hU : d / a ≤ U) :
    ∑ i ∈ range ⌊U⌋₊, wq Ω a (a * (d / a - i)) = prefixMass Ω d / a := by
  have h := sum_aw hΩ ha d ⌊U⌋₊
  rw [← Finset.mul_sum] at h
  have hn : d - (⌊U⌋₊ : ℝ) * a ≤ a := by
    have h1 : d / a < ⌊U⌋₊ + 1 := by
      have := Nat.lt_floor_add_one U
      have h0 : (0 : ℝ) ≤ d / a := div_nonneg hd ha.le
      calc d / a ≤ U := hU
        _ < _ := this
    rw [div_lt_iff₀ ha] at h1
    nlinarith
  rw [(field_zero hΩ ha hleast hn).2, sub_zero] at h
  rw [eq_div_iff ha.ne', mul_comm, h]

end Tele

/-! ### the generic normalisation of `prop:cj-unirec` -/

/-- Choice of `U` (proof of `prop:cj-unirec`, "归一化"): either `B d < F` (take `U = u`, needs `H ≤ h`), or
`h < H`, `B = 1 - H/(r+1)`, `d - 1/(r+1) < F` (take `U = u(1-h/(r+1))/B`). In both cases `U ≥ u`, the
relaxed legality holds and `B U < F/a`. -/
theorem normalise {d a F H B : ℝ} (hd : 0 < d) (ha : 0 < a) (hB : 0 < B)
    (hF : (H ≤ 1 / d ∧ B * d < F) ∨
      (1 / d < H ∧ B = 1 - H / ((⌊H⌋₊ : ℝ) + 1) ∧ d - 1 / ((⌊H⌋₊ : ℝ) + 1) < F)) :
    ∃ U : ℝ, d / a ≤ U ∧
      (∀ k : ℕ, ⌊H⌋₊ + 1 ≤ k → ((k : ℝ) - 1 / d) * (d / a) ≤ ((k : ℝ) - H) * U) ∧ B * U < F / a := by
  rcases hF with ⟨hHh, hBF⟩ | ⟨hhH, hBe, hFe⟩
  · refine ⟨d / a, le_rfl, fun k _ => ?_, ?_⟩
    · have : (0 : ℝ) ≤ d / a := by positivity
      nlinarith
    · rw [mul_div_assoc', div_lt_div_iff_of_pos_right ha]
      exact hBF
  · set r : ℝ := (⌊H⌋₊ : ℝ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hr1 : 0 < r + 1 := by linarith
    set c : ℝ := 1 - (1 / d) / (r + 1)
    have hcB : B ≤ c := by
      rw [hBe]
      have := div_le_div_of_nonneg_right hhH.le hr1.le
      linarith
    refine ⟨(d / a) * c / B, ?_, fun k hk => ?_, ?_⟩
    · rw [le_div_iff₀ hB]
      have : (0 : ℝ) ≤ d / a := by positivity
      nlinarith
    · have hk' : r + 1 ≤ (k : ℝ) := by simp only [r]; exact_mod_cast hk
      -- `(k-h) B ≤ (k-H) c`, i.e. `(H-h)(k-(r+1)) ≥ 0` after scaling by `r+1`
      have key : ((k : ℝ) - 1 / d) * B ≤ ((k : ℝ) - H) * c := by
        rw [hBe]
        have e : ((k : ℝ) - H) * c - ((k : ℝ) - 1 / d) * (1 - H / (r + 1)) =
            (H - 1 / d) * ((k : ℝ) - (r + 1)) / (r + 1) := by
          simp only [c]; field_simp; ring
        have : 0 ≤ (H - 1 / d) * ((k : ℝ) - (r + 1)) / (r + 1) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) hr1.le
        linarith
      have hu : (0 : ℝ) ≤ d / a := by positivity
      have e2 : ((k : ℝ) - H) * (d / a * c / B) = (d / a) * (((k : ℝ) - H) * c) / B := by ring
      rw [e2, le_div_iff₀ hB]
      nlinarith
    · have e : B * (d / a * c / B) = (d * c) / a := by field_simp
      rw [e, div_lt_div_iff_of_pos_right ha]
      have : d * c = d - 1 / (r + 1) := by simp only [c]; field_simp
      linarith

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.normalise
#print axioms Shortcut.W8LOW.Low.sum_wq_eq
#print axioms Shortcut.W8LOW.Low.env_ge_U7
