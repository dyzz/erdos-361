module
public import Shortcut.W8.Reduction
public import Shortcut.W8LOW.Low.LowII
public import Shortcut.W8LOW.Low.LowI
public import Shortcut.W8LOW.Low.FamWord
public import Shortcut.W8LOW.Low.L3Model
public import Shortcut.W8LOW.Low.IdxRule

@[expose] public section


/-! # W8LOW: prop:cj-lowcut (ii) at model level — the input `LowCutII` of W8T

* `gen_At`: bottom mass labels generate `ℤ/q` and the top layer is nonempty ⇒ `A(d)` generates `G`;
* `exists_min_half`: a half-full σ-subgroup avoiding `ν` of minimal index;
* `vert_ndvd`: `r < ℓ ⇒ ℓ ∤ [G:U]`;
* `f_lower`: unpaid, `1/(n+1) ≤ d ≤ 1/n` ⇒ `F(d) > d/(n+3)` (eq:cj-Slow);
* `ell_bound`: `1/(ℓ-2) < d`, `n d ≤ 1` ⇒ `ℓ ≥ n+3`;
* **`lowcut_ii_model`**: exactly the body of W8T's `LowCutII` (reduced, unpaid, `1/8 < d ≤ 1/6`, clock
  `(a, ρ)`, half-full σ-subgroup `H ∌ ν` ⇒ `[G:H] ≥ 25`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set CoreJia Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

/-- a half-full σ-subgroup avoiding `ν` of minimal index -/
theorem exists_min_half {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {a d : ℝ} {σ ν : Q}
    (h : ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ ∃ y, HalfFull Ω a d H y) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (∃ y, HalfFull Ω a d H y) ∧
      (∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k : Q ⧸ K, ¬ HalfFull Ω a d K k) ∧
      (∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → (∃ y, HalfFull Ω a d K y) → H.index ≤ K.index) := by
  have hex : ∃ m, ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (∃ y, HalfFull Ω a d H y) ∧ H.index = m := by
    obtain ⟨H, h1, h2, h3⟩ := h; exact ⟨_, H, h1, h2, h3, rfl⟩
  obtain ⟨H, h1, h2, h3, hm⟩ := Nat.find_spec hex
  refine ⟨H, h1, h2, h3, fun K hσ hν hlt k hk => ?_, fun K hσ hν hy => ?_⟩
  · exact Nat.find_min hex (hm ▸ hlt) ⟨K, hσ, hν, ⟨k, hk⟩, rfl⟩
  · rw [hm]; exact Nat.find_min' hex ⟨K, hσ, hν, hy, rfl⟩

variable {q ℓ : ℕ} [NeZero q] [NeZero ℓ]

local notation "G" => ZMod q × ZMod ℓ

theorem gen_At (X : Model q ℓ) (hgenX : AddSubgroup.closure (Shortcut.W8.massLabels X) = ⊤)
    (htop : 0 < X.topMass) : AddSubgroup.closure ((At (lift X) X.d : Finset G) : Set G) = ⊤ := by
  set K := AddSubgroup.closure ((At (lift X) X.d : Finset G) : Set G)
  have hadm := lift_admissible X
  have h0 : ∀ x : ZMod q, ((x, 0) : G) ∈ K := by
    have hle : AddSubgroup.closure (Shortcut.W8.massLabels X) ≤
        K.comap (AddMonoidHom.inl (ZMod q) (ZMod ℓ)) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      simp only [Shortcut.W8.massLabels, Set.mem_setOf_eq, intervalMass] at hx
      have hne : volume (X.layers 0 x ∩ Icc 0 X.d) ≠ 0 := fun h0 => by simp [h0] at hx
      obtain ⟨t, ht1, ht2⟩ := nonempty_of_measure_ne_zero hne
      apply AddSubgroup.subset_closure
      simp only [At, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
        AddMonoidHom.inl_apply]
      exact ⟨t, by simpa [lift] using ht1, ht2⟩
    rw [hgenX] at hle
    intro x
    exact hle (AddSubgroup.mem_top x)
  have h1 : ((0, 1) : G) ∈ K := by
    obtain ⟨g, e, he, hed⟩ := top_point X htop
    have hmem : ∀ t : ZMod ℓ, ((g, t) : G) ∈ K := by
      intro t
      apply AddSubgroup.subset_closure
      simp only [At, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      have he' : e ∈ lift X (g, t) := X.valid.nested _ _ (val_le_pred t) le_rfl g he
      exact ⟨e, he', hadm.nonnegative _ _ he', hed⟩
    have := K.sub_mem (hmem 1) (h0 g)
    simpa using this
  apply eq_top_iff.2
  rintro ⟨x, y⟩ -
  have : ((x, y) : G) = (x, 0) + y.val • ((0, 1) : G) := by ext <;> simp
  rw [this]; exact K.add_mem (h0 x) (K.nsmul_mem h1 _)

theorem vert_ndvd (X : Model q ℓ) (htop : 0 < X.topMass) {U : AddSubgroup G}
    (hr : (actSet (lift X) X.d U).card < ℓ) : ¬ ℓ ∣ U.index := by
  have hv := vert_of_lt X htop hr
  set V := (AddMonoidHom.fst (ZMod q) (ZMod ℓ)).ker
  have hVU : V ≤ U := by
    rintro ⟨x, y⟩ hx
    simp only [V, AddMonoidHom.mem_ker, AddMonoidHom.coe_fst] at hx
    rw [hx]; exact hv y
  have hVi : V.index = q := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 Prod.fst_surjective]
    simp
  have hdvd := AddSubgroup.index_dvd_of_le hVU
  rw [hVi] at hdvd
  intro hl
  have hlq := hl.trans hdvd
  have := Nat.Coprime.coprime_dvd_left hlq X.coprime
  rw [Nat.coprime_self] at this
  have := X.large; omega

theorem f_lower (X : Model q ℓ) (hu : ¬ X.Paid) {n : ℕ} (hn : 1 ≤ n) (h1 : 1 / ((n : ℝ) + 1) ≤ X.d)
    (h2 : X.d ≤ 1 / (n : ℝ)) : X.d / (n + 3) < prefixMass (lift X) X.d := by
  have hb : X.bound < prefixMass (lift X) X.d := by
    rw [prefixMass_lift]; exact lt_of_not_ge hu
  have e1 := env_ge_band n h1
  have e2 := env_ge_gap hn h1 h2
  have e3 := env_le_bound X
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := X.positive
  suffices X.d / (n + 3) ≤ max (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (X.d - 1 / ((n : ℝ) + 1)) by
    have := max_le e1 e2; linarith
  set N : ℝ := (n : ℝ)
  have hN1 : 0 < N + 1 := by linarith
  have hN2 : 0 < N + 2 := by linarith
  have hN3 : 0 < N + 3 := by linarith
  rcases le_or_gt (X.d * ((N + 1) * (N + 2))) (N + 3) with h | h
  · apply le_max_of_le_left
    rw [div_le_div_iff₀ hN3 (by positivity)]; linarith
  · apply le_max_of_le_right
    have : 1 / (N + 1) ≤ X.d - X.d / (N + 3) := by
      rw [div_le_iff₀ hN1]
      have e : (X.d - X.d / (N + 3)) * (N + 1) = X.d * ((N + 1) * (N + 2)) / (N + 3) := by
        field_simp; ring
      rw [e, le_div_iff₀ hN3]; linarith
    linarith

theorem ell_bound (X : Model q ℓ) (hc : 1 / ((ℓ - 2 : ℕ) : ℝ) < X.d) {n : ℕ} (hn : 1 ≤ n)
    (hnd : (n : ℝ) * X.d ≤ 1) : n + 3 ≤ ℓ := by
  have h7 := X.large
  have hL : (0 : ℝ) < ((ℓ - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < ℓ - 2 by omega)
  rw [div_lt_iff₀ hL] at hc
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have : (n : ℝ) < ((ℓ - 2 : ℕ) : ℝ) := by nlinarith
  have : n < ℓ - 2 := by exact_mod_cast this
  omega

/-- **prop:cj-lowcut (ii), model level**: the body of W8T's `LowCutII` -/
theorem lowcut_ii_model (X : Model q ℓ) (a : ℝ) (ρ : ZMod q) (hR : Shortcut.W8.Reduced X) (hu : ¬ X.Paid)
    (hd1 : 1 / 8 < X.d) (hd2 : X.d ≤ 1 / 6) (ha : 0 < a) (had : a ≤ X.d) (hρ : a ∈ X.layers 0 ρ)
    (hl : ∀ g t, t ∈ X.layers 0 g → 0 < t → a ≤ t)
    (H : AddSubgroup (ZMod q × ZMod ℓ)) (hσ : ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H)
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H) (y : (ZMod q × ZMod ℓ) ⧸ H)
    (hy : HalfFull (lift X) a X.d H y) : 25 ≤ H.index := by
  by_contra hlt; push Not at hlt
  have C := lift_clock X ha had hρ hl
  have := model_cyclic X
  obtain ⟨H0, hσ0, hν0, hy0, hmin0, hle0⟩ := exists_min_half ⟨H, hσ, hν, y, hy⟩
  have hI24 : H0.index ≤ 24 := by have := hle0 H hσ hν ⟨y, hy⟩; omega
  have hgen := gen_At X hR.generates hR.top_pos
  have hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val := fun p hp hpq => (hR.primes p hp hpq).2
  have key : ∀ n : ℕ, 6 ≤ n → n ≤ 7 → (n : ℝ) * X.d ≤ 1 → 1 < ((n : ℝ) + 1) * X.d →
      1 / ((n : ℝ) + 1) ≤ X.d → X.d ≤ 1 / (n : ℝ) → False := by
    intro n hn6 hn7 hnd hnd' h1 h2
    have hℓ := ell_bound X hR.cutoff_gt (by omega) hnd
    exact lowcut_ii_core C hn6 hn7 hnd hgen (fun K hK => indices_i X hu K hK n (by omega) hnd)
      (f_lower X hu (by omega) h1 h2)
      (fun U _ hφ => L3_model X hu ha had hρ hl hR.top_pos hφ (by omega) hnd hnd' hℓ)
      hσ0 hy0 hmin0 hℓ X.prime (fun U hr => vert_ndvd X hR.top_pos hr)
      (index_rule X hu hdiv H0 hν0 (by omega) hnd) hI24
  rcases le_or_gt X.d (1 / 7) with h7 | h7
  · exact key 7 (by norm_num) le_rfl (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  · exact key 6 le_rfl (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)

/-- **prop:cj-lowcut (i), model level**: the body of W8T's `LowCutI` -/
theorem lowcut_i_model (X : Model q ℓ) (hR : Shortcut.W8.Reduced X) (hd8 : X.d ≤ 1 / 8) : X.Paid := by
  by_contra hu
  obtain ⟨a, ρ, ha, had, hρ, hl⟩ := hR.clock
  have C := lift_clock X ha had hρ hl
  have := model_cyclic X
  have hd := X.positive
  set n := ⌊1 / X.d⌋₊ with hn
  have hinv : 0 ≤ 1 / X.d := by positivity
  have hfl : (n : ℝ) ≤ 1 / X.d := Nat.floor_le hinv
  have hfl' : 1 / X.d < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn8 : 8 ≤ n := by
    rw [hn]; apply Nat.le_floor
    rw [le_div_iff₀ hd]; push_cast; linarith
  have hnd : (n : ℝ) * X.d ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hfl hd.le
    rwa [one_div, inv_mul_cancel₀ hd.ne'] at this
  have hnd' : 1 < ((n : ℝ) + 1) * X.d := by
    have := mul_lt_mul_of_pos_right hfl' hd
    rwa [one_div, inv_mul_cancel₀ hd.ne'] at this
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : 1 / ((n : ℝ) + 1) ≤ X.d := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : X.d ≤ 1 / (n : ℝ) := by
    rw [le_div_iff₀ hN]; linarith
  have hℓ := ell_bound X hR.cutoff_gt (by omega) hnd
  have hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val := fun p hp hpq => (hR.primes p hp hpq).2
  have hsel : ∃ U : AddSubgroup (ZMod q × ZMod ℓ), ∃ T : Finset ((ZMod q × ZMod ℓ) ⧸ U),
      ((ρ, 0) : ZMod q × ZMod ℓ) ∈ U ∧ T ⊆ actSet (lift X) X.d U ∧ T.Nonempty ∧
      (∀ c, HalfFull (lift X) a X.d U c → c ∈ T) ∧
      (((X.eta, -1) : ZMod q × ZMod ℓ) : (ZMod q × ZMod ℓ) ⧸ U) ∉ 2 • T + (n - 2) • actSet (lift X) X.d U ∧
      (2 • T + (n - 2) • actSet (lift X) X.d U).addStab = {0} ∧
      (n - 2) * ((actSet (lift X) X.d U).card - 1) + 2 * T.card ≤ U.index ∧
      (U.index : ℝ) * prefixMass (lift X) X.d ≤
        ((actSet (lift X) X.d U).card + eD (lift X) a X.d U) * X.d / 2 := by
    by_cases hA : ∃ H : AddSubgroup (ZMod q × ZMod ℓ), ((ρ, 0) : ZMod q × ZMod ℓ) ∈ H ∧
        ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ H ∧ ∃ y, HalfFull (lift X) a X.d H y
    · obtain ⟨H0, hσ0, -, hy0, hmin0, -⟩ := exists_min_half hA
      obtain ⟨U, T, hHU, h3, h4, h5, h6, h7, h8, h9, -⟩ := select_A C (by omega) hnd hσ0 hy0 hmin0
      exact ⟨U, T, hHU hσ0, h3, h4, h5, h6, h7, h8, h9⟩
    · push Not at hA
      have hfam := hfam_of_unpaid X hu hR.zero_time ha had hρ hl (n - 2) X.d hd.le (by
        rw [Nat.cast_sub (by omega)]; push_cast; linarith)
      exact select_B C (by omega) (fun K hσ hν k hk => hA K hσ hν k hk) hfam
  exact lowcut_i_core C hn8 hnd (gen_At X hR.generates hR.top_pos)
    (fun K hK => indices_i X hu K hK n (by omega) hnd) (f_lower X hu (by omega) h1 h2)
    (fun U _ hφ => L3_model X hu ha had hρ hl hR.top_pos hφ (by omega) hnd hnd' hℓ)
    hℓ (fun U hr => vert_ndvd X hR.top_pos hr)
    (fun K hK => index_rule X hu hdiv K hK (by omega) hnd) hsel

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.lowcut_ii_model
#print axioms Shortcut.W8LOW.Low.lowcut_i_model
