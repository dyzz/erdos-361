module
public import Shortcut.W8LOW.Low.Window
public import CoreJia.Contract

@[expose] public section


/-! # W8LOW: half-word reflection (the parity refinement in the proof of prop:cj-unirec)

If every time occurs with even multiplicity (`ts = hs ++ hs`), `Σ t_i ≤ 1 + a` and `Σ w(t_i) > 1`, then for the
stabilizer `H` of `S = Σ A(t_i) + ⟨σ⟩` (`σ ∈ H`, `ν ∉ H`), the half sum `T = Σ_{t∈hs} Ā(t)` in `Q/H` and its
reflection `ν̄ - T` are disjoint and miss the fixed points `{y : 2y = ν̄}`; with Kneser in `Q/H` (trivial
stabilizer) this gives `2 Σ_{t∈hs} r_H(t) + 2 + #{y : 2y = ν̄} ≤ [Q:H] + 2|hs|` (`window_even`). In a cyclic
quotient of even order with `ν̄ ∈ 2(Q/H)` the fixed-point count is `2`, which is the paper's
`I - 2 - 2·1_{2|I, 2|j}`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Set
open scoped Pointwise Classical

namespace Shortcut.W8LOW.Low

open Erdos361.Final

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem img_add (A B : Finset Q) (H : AddSubgroup Q) : img (A + B) H = img A H + img B H := by
  unfold img
  ext y
  simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨g, ⟨x, hx, z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, by rw [QuotientAddGroup.mk_add]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨x + z, ⟨x, hx, z, hz, rfl⟩, by rw [QuotientAddGroup.mk_add]⟩

theorem img_sum (H : AddSubgroup Q) : ∀ L : List (Finset Q), img L.sum H = (L.map (img · H)).sum
  | [] => by ext y; simp [img]
  | A :: L => by rw [List.sum_cons, img_add, img_sum H L, List.map_cons, List.sum_cons]

theorem mem_img {A : Finset Q} {H : AddSubgroup Q} {y : Q ⧸ H} : y ∈ img A H ↔ ∃ g ∈ A, (g : Q ⧸ H) = y := by
  unfold img; rw [Finset.mem_image]

variable {Ω : Q → Set ℝ} {a : ℝ} {σ ν : Q}

theorem zero_mem_sumA (hΩ : TargetAdmissible Ω ν) :
    ∀ M : List ℝ, (∀ t ∈ M, 0 ≤ t) → (0 : Q) ∈ (M.map (At Ω)).sum
  | [], _ => by simp
  | t :: M, hM => by
    rw [List.map_cons, List.sum_cons]
    exact Finset.mem_add.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, hΩ.origin, le_rfl,
      hM t (by simp)⟩, 0, zero_mem_sumA hΩ M fun s hs => hM s (List.mem_cons_of_mem _ hs), add_zero 0⟩

/-- **half-word reflection** -/
theorem window_even_av (hΩ : TargetAdmissible Ω ν) (hs : List ℝ)
    (hts : ∀ t ∈ hs, 0 ≤ t) (hhs : hs ≠ []) (hνS : ν ∉ ((hs ++ hs).map (At Ω)).sum + cyc σ) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      2 * (hs.map fun t => (cls Ω t H).card).sum + 2 +
          (Finset.univ.filter fun y : Q ⧸ H => y + y = (ν : Q ⧸ H)).card ≤ H.index + 2 * hs.length := by
  set ts := hs ++ hs with hts_def
  have hts' : ∀ t ∈ ts, 0 ≤ t := fun t ht => by
    rcases List.mem_append.1 ht with h | h <;> exact hts t h
  obtain ⟨hσJ, _, _⟩ := winquot_card hΩ ts hts' hνS
  set S := (ts.map (At Ω)).sum + cyc σ with hSdef
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hσJ
  set H : AddSubgroup Q := AddAction.stabilizer Q (S : Set Q) with hHdef
  have hJ : (S.addStab : Set Q) = H := Finset.coe_addStab hSne
  have hσH : σ ∈ H := by have : σ ∈ (S.addStab : Set Q) := hσJ; rwa [hJ] at this
  -- `S + H ⊆ S`
  have hSH : ∀ s ∈ S, ∀ h ∈ H, s + h ∈ S := by
    intro s hs h hh
    have hh' : h ∈ (S.addStab : Set Q) := by rw [hJ]; exact hh
    have : s + h ∈ S + S.addStab := Finset.add_mem_add hs hh'
    rwa [Finset.add_addStab] at this
  have h0cyc : (0 : Q) ∈ cyc σ := (mem_cyc σ 0).2 (AddSubgroup.zero_mem _)
  have hAS : ∀ g ∈ (ts.map (At Ω)).sum, g ∈ S := fun g hg => Finset.mem_add.2 ⟨g, hg, 0, h0cyc, add_zero g⟩
  -- `ν ∉ H`
  have hνH : ν ∉ H := by
    intro h
    have h0 : (0 : Q) ∈ (ts.map (At Ω)).sum := zero_mem_sumA hΩ ts hts'
    exact hνS (by simpa using hSH 0 (hAS 0 h0) ν h)
  refine ⟨H, hσH, hνH, ?_⟩
  -- the half sum in `Q/H`
  set Ahs := (hs.map (At Ω)).sum with hAhs
  set T : Finset (Q ⧸ H) := img Ahs H with hT
  have hTsum : T = (hs.map fun t => cls Ω t H).sum := by
    rw [hT, hAhs, img_sum, List.map_map]
    simp only [Function.comp_def, cls]
    convert rfl
  have htsA : (ts.map (At Ω)).sum = Ahs + Ahs := by rw [hts_def, List.map_append, List.sum_append]
  -- `ν̄ ∉ T + T`
  have hνTT : ∀ x ∈ T, ∀ y ∈ T, x + y ≠ (ν : Q ⧸ H) := by
    intro x hx y hy hxy
    obtain ⟨g1, hg1, rfl⟩ := mem_img.1 hx
    obtain ⟨g2, hg2, rfl⟩ := mem_img.1 hy
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq] at hxy
    have hg : g1 + g2 ∈ S := hAS _ (by rw [htsA]; exact Finset.add_mem_add hg1 hg2)
    have := hSH _ hg _ hxy
    exact hνS (by rwa [add_neg_cancel_left] at this)
  -- three disjoint pieces
  set Fx := Finset.univ.filter fun y : Q ⧸ H => y + y = (ν : Q ⧸ H) with hFx
  set R := T.image fun x => (ν : Q ⧸ H) - x with hR
  have hRcard : R.card = T.card := Finset.card_image_of_injective _ (fun x y h => by simpa using h)
  have hd1 : Disjoint T R := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxR
    exact hνTT _ hx _ hy (by abel)
  have hd2 : Disjoint (T ∪ R) Fx := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    have h2 : x + x = (ν : Q ⧸ H) := (Finset.mem_filter.1 hxF).2
    rcases Finset.mem_union.1 hx with h | h
    · exact hνTT _ h _ h h2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      have : y + y = (ν : Q ⧸ H) := by
        have e : (ν : Q ⧸ H) - y + ((ν : Q ⧸ H) - y) = (ν : Q ⧸ H) := h2
        calc y + y = (ν : Q ⧸ H) + (ν : Q ⧸ H) - ((ν : Q ⧸ H) - y + ((ν : Q ⧸ H) - y)) := by abel
          _ = (ν : Q ⧸ H) := by rw [e]; abel
      exact hνTT _ hy _ hy this
  have hcardI : Fintype.card (Q ⧸ H) = H.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hpieces : T.card + T.card + Fx.card ≤ H.index := by
    have h := Finset.card_le_univ ((T ∪ R) ∪ Fx)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hRcard, hcardI] at h
    exact h
  -- Kneser in `Q/H`: the stabilizer of `T` is trivial
  have hne : ∀ X ∈ hs.map fun t => cls Ω t H, X.Nonempty := by
    intro X hX
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hX
    exact ⟨_, mem_img.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, hΩ.origin, le_rfl, hts t ht⟩, rfl⟩⟩
  have hk := kneserL (hs.map fun t => cls Ω t H) (by simpa using hhs) hne
  rw [← hTsum] at hk
  have h0A : (0 : Q) ∈ Ahs := zero_mem_sumA hΩ hs hts
  have hTne : T.Nonempty := ⟨_, mem_img.2 ⟨0, h0A, rfl⟩⟩
  have hK0 : T.addStab = {0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨hTne.zero_mem_addStab, ?_⟩
    intro k hk
    obtain ⟨κ, rfl⟩ := QuotientAddGroup.mk_surjective k
    rw [QuotientAddGroup.eq_zero_iff]
    have hκ : κ ∈ (S.addStab : Set Q) := by
      rw [Finset.mem_coe, Finset.mem_addStab' hSne]
      intro b hb
      obtain ⟨s0, hs0, c, hc, rfl⟩ := Finset.mem_add.1 hb
      rw [htsA] at hs0
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hs0
      have hu' : ((u : Q ⧸ H) + (κ : Q ⧸ H)) ∈ T := by
        have : (u : Q ⧸ H) + κ ∈ T + T.addStab := Finset.add_mem_add (mem_img.2 ⟨u, hu, rfl⟩) hk
        rwa [Finset.add_addStab] at this
      obtain ⟨u', hu'A, hu'e⟩ := mem_img.1 hu'
      rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq] at hu'e
      have hb' : u' + v + c ∈ S :=
        Finset.mem_add.2 ⟨u' + v, by rw [htsA]; exact Finset.add_mem_add hu'A hv, c, hc, rfl⟩
      have := hSH _ hb' _ hu'e
      rw [vadd_eq_add]
      convert this using 1
      abel
    rwa [hJ] at hκ
  have hsumeq : ((hs.map fun t => cls Ω t H).map fun X => (X + T.addStab).card).sum =
      (hs.map fun t => (cls Ω t H).card).sum := by
    rw [hK0, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp
  rw [hsumeq, hK0, Finset.card_singleton, List.length_map] at hk
  have final : 2 * (hs.map fun t => (cls Ω t H).card).sum + 2 + Fx.card ≤ H.index + 2 * hs.length := by
    omega
  convert final

/-- **half-word reflection** (lem:cj-winquot (d), even multiplicities) from a window sum above one -/
theorem window_even (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) (hs : List ℝ)
    (hts : ∀ t ∈ hs, 0 ≤ t) (hsum : 2 * hs.sum ≤ 1 + a) (hw : 1 < 2 * (hs.map (wq Ω a)).sum) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      2 * (hs.map fun t => (cls Ω t H).card).sum + 2 +
          (Finset.univ.filter fun y : Q ⧸ H => y + y = (ν : Q ⧸ H)).card ≤ H.index + 2 * hs.length := by
  have hhs : hs ≠ [] := by
    rintro rfl
    simp at hw
    linarith
  have hsum' : (hs ++ hs).sum ≤ 1 + a := by rw [List.sum_append]; linarith
  have hw' : 1 < ((hs ++ hs).map (wq Ω a)).sum := by rw [List.map_append, List.sum_append]; linarith
  exact window_even_av hΩ hs hts hhs (winquot_d_avoid hΩ ha hσ (hs ++ hs) hsum' hw')

/-- fixed points of the reflection `y ↦ ν̄ - y`: at least one if `ν ∈ 2Q`, at least two if moreover `[Q:H]` is
even -/
theorem fix_card {H : AddSubgroup Q} {μ : Q} (hμ : ν = μ + μ) :
    (if 2 ∣ H.index then 2 else 1) ≤
      (Finset.univ.filter fun y : Q ⧸ H => y + y = (ν : Q ⧸ H)).card := by
  have hfix : ((μ : Q ⧸ H) + (μ : Q ⧸ H)) = (ν : Q ⧸ H) := by rw [hμ, QuotientAddGroup.mk_add]
  split_ifs with h2
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hc : 2 ∣ Fintype.card (Q ⧸ H) := by
      rwa [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card]
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card 2 hc
    have hz0 : z ≠ 0 := by
      intro h; rw [h, addOrderOf_zero] at hz; omega
    have hzz : z + z = 0 := by
      rw [← two_nsmul, ← hz]; exact addOrderOf_nsmul_eq_zero z
    have hsub : ({(μ : Q ⧸ H), (μ : Q ⧸ H) + z} : Finset (Q ⧸ H)) ⊆
        Finset.univ.filter fun y : Q ⧸ H => y + y = (ν : Q ⧸ H) := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hy with rfl | rfl
      · exact hfix
      · calc (μ : Q ⧸ H) + z + ((μ : Q ⧸ H) + z) = ((μ : Q ⧸ H) + (μ : Q ⧸ H)) + (z + z) := by abel
          _ = (ν : Q ⧸ H) := by rw [hzz, add_zero, hfix]
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (by intro h; apply hz0; simpa using h.symm)] at this
  · exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfix⟩⟩

/-- **half-word reflection**, numeric form: for `ν ∈ 2Q`,
`2Σ_{t∈hs} r_H(t) + 2 + 2·1_{2|I} ≤ I + 2|hs|` (odd `I`: `+1`) -/
theorem window_even' (hΩ : TargetAdmissible Ω ν) (ha : 0 < a) (hσ : a ∈ Ω σ) {μ : Q} (hμ : ν = μ + μ)
    (hs : List ℝ) (hts : ∀ t ∈ hs, 0 ≤ t) (hsum : 2 * hs.sum ≤ 1 + a)
    (hw : 1 < 2 * (hs.map (wq Ω a)).sum) :
    ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧
      2 * (hs.map fun t => (cls Ω t H).card).sum + 2 + (if 2 ∣ H.index then 2 else 1) ≤
        H.index + 2 * hs.length := by
  obtain ⟨H, h1, h2, h3⟩ := window_even hΩ ha hσ hs hts hsum hw
  exact ⟨H, h1, h2, le_trans (Nat.add_le_add_left (fix_card hμ) _) h3⟩

/-- the target of a model is even: `ν = (η,-1) ∈ 2G` when every prime dividing `q` divides `η` -/
theorem model_target_even {q ℓ : ℕ} [NeZero q] [NeZero ℓ] (X : CoreJia.Model q ℓ)
    (hdiv : ∀ p, p.Prime → p ∣ q → p ∣ X.eta.val) :
    ∃ μ : ZMod q × ZMod ℓ, ((X.eta, -1) : ZMod q × ZMod ℓ) = μ + μ := by
  have hℓodd : ¬ 2 ∣ ℓ := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two X.prime).1 h
    have := X.large; omega
  -- second coordinate
  obtain ⟨c, hc⟩ : ∃ c : ZMod ℓ, (-1 : ZMod ℓ) = c + c := by
    refine ⟨(((ℓ - 1) / 2 : ℕ) : ZMod ℓ), ?_⟩
    rw [← Nat.cast_add, show (ℓ - 1) / 2 + (ℓ - 1) / 2 = ℓ - 1 by omega]
    have hl : 1 ≤ ℓ := by have := X.large; omega
    rw [Nat.cast_sub hl, ZMod.natCast_self, Nat.cast_one, zero_sub]
  -- first coordinate
  obtain ⟨b, hb⟩ : ∃ b : ZMod q, X.eta = b + b := by
    by_cases h2 : 2 ∣ q
    · obtain ⟨k, hk⟩ := hdiv 2 Nat.prime_two h2
      refine ⟨(k : ZMod q), ?_⟩
      rw [← Nat.cast_add, show k + k = 2 * k by ring, ← hk, ZMod.natCast_zmod_val]
    · have hcop : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2
      set u := ZMod.unitOfCoprime 2 hcop
      refine ⟨X.eta * ((u⁻¹ : (ZMod q)ˣ) : ZMod q), ?_⟩
      have hu : ((u : (ZMod q)ˣ) : ZMod q) = 2 := by simp [u]
      calc X.eta = X.eta * (((u : (ZMod q)ˣ) : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
            rw [Units.mul_inv, mul_one]
        _ = X.eta * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) + X.eta * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) := by
            rw [hu]; ring
  exact ⟨(b, c), by ext <;> simp [hb, hc]⟩

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.window_even_av
#print axioms Shortcut.W8LOW.Low.window_even
#print axioms Shortcut.W8LOW.Low.window_even'
#print axioms Shortcut.W8LOW.Low.model_target_even
