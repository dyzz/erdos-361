module
public import Shortcut.W8UP.Borel
public import W0Lean.Vendor.Kneser

@[expose] public section


/-! # Sumsets in a finite abelian 3-group

The two counting facts behind the three-layer grouping of Theorem 8.221: for subsets of a group of
order `3·l` (`l` a power of three) with at least `2l+1-i` elements each, the sum has at least
`3l+1-i` elements, and a threefold sum is everything. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Pointwise

namespace Shortcut.W8UP

theorem mult_step {s x l : ℕ} (hs : 0 < s) (h1 : s ∣ x) (h2 : s ∣ l) (h3 : l < x) :
    l + s ≤ x := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  have : b < a := lt_of_mul_lt_mul_left h3 (Nat.zero_le s)
  calc s * b + s = s * (b + 1) := by ring
    _ ≤ s * a := Nat.mul_le_mul_left s (by omega)

section group3
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] {k : ℕ}

/-- The stabilizer of a finset divides the order of the group. -/
theorem card_addStab_dvd_card_univ (D : Finset K) (hD : D.Nonempty) :
    #D.addStab ∣ Fintype.card K := by
  have h0 : (0 : K) ∈ D.addStab := Finset.zero_mem_addStab.mpr hD
  have hu : (Finset.univ : Finset K) + D.addStab = Finset.univ := by
    refine Finset.Subset.antisymm (Finset.subset_univ _) fun x _ => ?_
    have hx : x = x + 0 := by abel
    rw [hx]
    exact Finset.add_mem_add (Finset.mem_univ _) h0
  have := Finset.card_addStab_dvd_card_add_addStab (Finset.univ : Finset K) D
  rwa [hu, Finset.card_univ] at this

/-- The stabilizer of a proper sumset in a group of order `3^(k+1)` divides `3^k`. -/
theorem addStab_dvd_pow (hK : Fintype.card K = 3 ^ (k + 1)) {D : Finset K} (hD : D.Nonempty)
    (hne : D ≠ Finset.univ) : #D.addStab ∣ 3 ^ k := by
  have hdvd := card_addStab_dvd_card_univ D hD
  rw [hK] at hdvd
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd
  have hjk : j ≤ k := by
    by_contra h
    have hjk1 : j = k + 1 := by omega
    subst hjk1
    have hcard : #D.addStab = Fintype.card K := by rw [hjeq, hK]
    have hsub : D.addStab ⊆ Finset.univ := Finset.subset_univ _
    have heq : D.addStab = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_univ])
    have : D + D.addStab = D := Finset.add_addStab D
    rw [heq] at this
    refine hne ?_
    obtain ⟨x, hx⟩ := hD
    refine Finset.Subset.antisymm (Finset.subset_univ _) fun y _ => ?_
    rw [← this]
    have hy : y = x + (y - x) := by abel
    rw [hy]
    exact Finset.add_mem_add hx (Finset.mem_univ _)
  rw [hjeq]
  exact pow_dvd_pow 3 hjk

/-- `A ⊆ A + stab`. -/
theorem subset_add_addStab {A D : Finset K} (hD : D.Nonempty) : A ⊆ A + D.addStab := by
  intro a ha
  have h0 : (0 : K) ∈ D.addStab := Finset.zero_mem_addStab.mpr hD
  have ha0 : a = a + 0 := by abel
  rw [ha0]
  exact Finset.add_mem_add ha h0

/-- Kneser step: with `#A, #B ≥ l+1` either `A+B` is everything or `#(A+B) ≥ #A + l`. -/
theorem kneser_pair_core (hK : Fintype.card K = 3 ^ (k + 1)) {A B : Finset K}
    (hA : 3 ^ k + 1 ≤ #A) (hB : 3 ^ k + 1 ≤ #B) :
    A + B = Finset.univ ∨ #A + 3 ^ k ≤ #(A + B) := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hDne : (A + B).Nonempty := hAne.add hBne
  by_cases hfull : A + B = Finset.univ
  · exact Or.inl hfull
  refine Or.inr ?_
  set H := (A + B).addStab with hH
  have hsdvd : #H ∣ 3 ^ k := addStab_dvd_pow hK hDne hfull
  have hspos : 0 < #H := Finset.card_pos.mpr (Finset.addStab_nonempty.mpr hDne)
  have hB' : #B ≤ #(B + H) := Finset.card_le_card (subset_add_addStab hDne)
  have hBdvd : #H ∣ #(B + H) := Finset.card_addStab_dvd_card_add_addStab B (A + B)
  have hexp : 3 ^ k + #H ≤ #(B + H) := mult_step hspos hBdvd hsdvd (by omega)
  have hA' : #A ≤ #(A + H) := Finset.card_le_card (subset_add_addStab hDne)
  have hkn := Finset.add_kneser A B
  rw [← hH] at hkn
  omega


/-- **Kneser step**: `#A, #B ≥ 2l+1-i` forces `#(A+B) ≥ 3l+1-i` (`l = 3^k`, `1 ≤ i ≤ l`). -/
theorem kneser_pair (hK : Fintype.card K = 3 ^ (k + 1)) {A B : Finset K} {i : ℕ}
    (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ k) (hA : 2 * 3 ^ k + 1 - i ≤ #A)
    (hB : 2 * 3 ^ k + 1 - i ≤ #B) : 3 * 3 ^ k + 1 - i ≤ #(A + B) := by
  have hA' : 3 ^ k + 1 ≤ #A := by omega
  have hB' : 3 ^ k + 1 ≤ #B := by omega
  rcases kneser_pair_core hK hA' hB' with hfull | hge
  · rw [hfull, Finset.card_univ, hK]
    have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    omega
  · omega

/-- **Threefold sums are everything**. -/
theorem kneser_triple (hK : Fintype.card K = 3 ^ (k + 1)) {A B C : Finset K} {i : ℕ}
    (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ k) (hA : 2 * 3 ^ k + 1 - i ≤ #A)
    (hB : 2 * 3 ^ k + 1 - i ≤ #B) (hC : 2 * 3 ^ k + 1 - i ≤ #C) :
    A + B + C = Finset.univ := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hA' : 3 ^ k + 1 ≤ #A := by omega
  have hB' : 3 ^ k + 1 ≤ #B := by omega
  by_contra hfull
  have hDne : (A + B + C).Nonempty := (hAne.add hBne).add hCne
  set H := (A + B + C).addStab with hH
  have hsdvd : #H ∣ 3 ^ k := addStab_dvd_pow hK hDne hfull
  have hspos : 0 < #H := Finset.card_pos.mpr (Finset.addStab_nonempty.mpr hDne)
  -- the double sum is large
  have hAB : 2 * 3 ^ k < #(A + B) := by
    rcases kneser_pair_core hK hA' hB' with hf | hge
    · rw [hf, Finset.card_univ, hK]; omega
    · omega
  have hABH : #(A + B) ≤ #(A + B + H) := Finset.card_le_card (subset_add_addStab hDne)
  have hABdvd : #H ∣ #(A + B + H) := Finset.card_addStab_dvd_card_add_addStab (A + B) (A + B + C)
  have hABexp : 2 * 3 ^ k + #H ≤ #(A + B + H) :=
    mult_step hspos hABdvd (Dvd.dvd.mul_left hsdvd 2) (by omega)
  have hCH : #C ≤ #(C + H) := Finset.card_le_card (subset_add_addStab hDne)
  have hCdvd : #H ∣ #(C + H) := Finset.card_addStab_dvd_card_add_addStab C (A + B + C)
  have hCexp : 3 ^ k + #H ≤ #(C + H) := mult_step hspos hCdvd hsdvd (by omega)
  have hkn := Finset.add_kneser (A + B) C
  rw [← hH] at hkn
  have hle : #(A + B + C) ≤ Fintype.card K := by
    simpa [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ (A + B + C))
  rw [hK] at hle
  omega

end group3
section fibers
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Translating a subset of a coset of `S` into `S`. -/
def transl (S : AddSubgroup G) [DecidablePred (· ∈ S)] (g₀ : G) (A : Finset G) : Finset ↥S :=
  (A.image (fun a => a - g₀)).subtype (· ∈ S)

theorem card_transl {S : AddSubgroup G} [DecidablePred (· ∈ S)] {g₀ : G} {A : Finset G} (hA : ∀ a ∈ A, a - g₀ ∈ S) :
    #(transl S g₀ A) = #A := by
  have h1 : ((A.image (fun a => a - g₀)).filter (· ∈ S)) = A.image (fun a => a - g₀) := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hA a ha
  rw [transl, Finset.card_subtype, h1,
    Finset.card_image_of_injective _ (fun x y h => by simpa using h)]

theorem mem_transl {S : AddSubgroup G} [DecidablePred (· ∈ S)] {g₀ : G} {A : Finset G} {x : ↥S} (hx : x ∈ transl S g₀ A) :
    g₀ + (x : G) ∈ A := by
  rw [transl, Finset.mem_subtype] at hx
  obtain ⟨a, ha, haa⟩ := Finset.mem_image.mp hx
  have : (x : G) = a - g₀ := haa.symm
  rw [this, show g₀ + (a - g₀) = a by abel]
  exact ha

/-- Kneser's step transported to two fibers of a quotient by a 3-group. -/
theorem fiber_pair {S : AddSubgroup G} [DecidablePred (· ∈ S)] {k : ℕ}
    (hS : Fintype.card ↥S = 3 ^ (k + 1)) {A B : Finset G} {g₀ g₁ : G}
    (hA : ∀ a ∈ A, a - g₀ ∈ S) (hB : ∀ b ∈ B, b - g₁ ∈ S) {i : ℕ}
    (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ k) (hAc : 2 * 3 ^ k + 1 - i ≤ #A)
    (hBc : 2 * 3 ^ k + 1 - i ≤ #B) : 3 * 3 ^ k + 1 - i ≤ #(A + B) := by
  classical
  have hkn := kneser_pair (K := ↥S) hS (A := transl S g₀ A) (B := transl S g₁ B) hi1 hil
    (by rw [card_transl hA]; exact hAc) (by rw [card_transl hB]; exact hBc)
  have hmap : ∀ x ∈ transl S g₀ A + transl S g₁ B, g₀ + g₁ + (x : G) ∈ A + B := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    have h1 := mem_transl ha
    have h2 := mem_transl hb
    have : g₀ + g₁ + ((a + b : ↥S) : G) = (g₀ + (a : G)) + (g₁ + (b : G)) := by
      push_cast
      abel
    rw [this]
    exact Finset.add_mem_add h1 h2
  have himg : (transl S g₀ A + transl S g₁ B).image (fun x : ↥S => g₀ + g₁ + (x : G)) ⊆ A + B :=
    fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hmap x hx
  have hinj : Function.Injective (fun x : ↥S => g₀ + g₁ + (x : G)) := by
    intro x y h
    have : (x : G) = (y : G) := by
      simpa using add_left_cancel h
    exact Subtype.ext this
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ hinj] at hc
  exact hkn.trans hc

/-- The threefold sum of three fibers covers the whole fiber. -/
theorem fiber_triple {S : AddSubgroup G} [DecidablePred (· ∈ S)] {k : ℕ}
    (hS : Fintype.card ↥S = 3 ^ (k + 1)) {A B C : Finset G} {g₀ g₁ g₂ : G}
    (hA : ∀ a ∈ A, a - g₀ ∈ S) (hB : ∀ b ∈ B, b - g₁ ∈ S) (hC : ∀ c ∈ C, c - g₂ ∈ S) {i : ℕ}
    (hi1 : 1 ≤ i) (hil : i ≤ 3 ^ k) (hAc : 2 * 3 ^ k + 1 - i ≤ #A)
    (hBc : 2 * 3 ^ k + 1 - i ≤ #B) (hCc : 2 * 3 ^ k + 1 - i ≤ #C) :
    ∀ g : G, g - (g₀ + g₁ + g₂) ∈ S → g ∈ A + B + C := by
  classical
  have hkn := kneser_triple (K := ↥S) hS (A := transl S g₀ A) (B := transl S g₁ B)
    (C := transl S g₂ C) hi1 hil (by rw [card_transl hA]; exact hAc)
    (by rw [card_transl hB]; exact hBc) (by rw [card_transl hC]; exact hCc)
  intro g hg
  have hmem : (⟨g - (g₀ + g₁ + g₂), hg⟩ : ↥S) ∈
      transl S g₀ A + transl S g₁ B + transl S g₂ C := by
    rw [hkn]; exact Finset.mem_univ _
  obtain ⟨y, hy, c, hc, hyc⟩ := Finset.mem_add.mp hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hy
  have h1 := mem_transl ha
  have h2 := mem_transl hb
  have h3 := mem_transl hc
  have hval : (g₀ + (a : G)) + (g₁ + (b : G)) + (g₂ + (c : G)) = g := by
    have e1 : ((y : ↥S) : G) = ((a : ↥S) : G) + ((b : ↥S) : G) := by rw [← hab]; push_cast; ring
    have e2 : (g - (g₀ + g₁ + g₂) : G) = ((y : ↥S) : G) + ((c : ↥S) : G) := by
      have := congrArg (fun z : ↥S => (z : G)) hyc
      simpa using this.symm
    rw [e1] at e2
    have : g = g₀ + g₁ + g₂ + (((a : ↥S) : G) + ((b : ↥S) : G) + ((c : ↥S) : G)) := by
      rw [← e2]; abel
    rw [this]; abel
  rw [← hval]
  exact Finset.add_mem_add (Finset.add_mem_add h1 h2) h3

/-- Pigeonhole: two fibers whose sizes add to more than the fiber size already cover a fiber. -/
theorem fiber_full {S : AddSubgroup G} [DecidablePred (· ∈ S)] {A B : Finset G} {g₀ g₁ : G}
    (hA : ∀ a ∈ A, a - g₀ ∈ S) (hB : ∀ b ∈ B, b - g₁ ∈ S)
    (hcard : Fintype.card ↥S < #A + #B) :
    ∀ g : G, g - (g₀ + g₁) ∈ S → g ∈ A + B := by
  intro g hg
  set x : ↥S := ⟨g - (g₀ + g₁), hg⟩ with hx
  set D : Finset ↥S := (transl S g₁ B).image (fun y => x - y) with hD
  have hDcard : #D = #B := by
    rw [hD, Finset.card_image_of_injective _ (fun u v h => by
      have : -u = -v := by
        have := congrArg (fun z : ↥S => z - x) h
        simpa [sub_sub_cancel_left] using this
      simpa using this), card_transl hB]
  have hinter : ((transl S g₀ A) ∩ D).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hun : #((transl S g₀ A) ∪ D) = #(transl S g₀ A) + #D := by
      exact Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hcon)
    have hle : #((transl S g₀ A) ∪ D) ≤ Fintype.card ↥S := by
      simpa using Finset.card_le_univ ((transl S g₀ A) ∪ D)
    rw [hun, card_transl hA, hDcard] at hle
    omega
  obtain ⟨z, hz⟩ := hinter
  rw [Finset.mem_inter] at hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [hD, Finset.mem_image] at hz2
  obtain ⟨y, hy, hyz⟩ := hz2
  have h1 := mem_transl hz1
  have h2 := mem_transl hy
  have hzv : ((z : ↥S) : G) = (x : G) - ((y : ↥S) : G) := by rw [← hyz]; simp
  have hxv : ((x : ↥S) : G) = g - (g₀ + g₁) := rfl
  have hval : (g₀ + (z : G)) + (g₁ + (y : G)) = g := by
    rw [hzv, hxv]
    abel
  rw [← hval]
  exact Finset.add_mem_add h1 h2

end fibers

end Shortcut.W8UP
end

#print axioms Shortcut.W8UP.kneser_pair
#print axioms Shortcut.W8UP.kneser_triple
#print axioms Shortcut.W8UP.fiber_pair
#print axioms Shortcut.W8UP.fiber_triple
#print axioms Shortcut.W8UP.fiber_full
