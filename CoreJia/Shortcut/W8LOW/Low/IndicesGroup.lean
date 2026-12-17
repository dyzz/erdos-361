module
public import Shortcut.W8LOW.Low.Indices
public import Shortcut.W8LOW.Low.PrimeIdx

@[expose] public section


/-! # W8LOW: the group step of lem:cj-d23-indices (CRT)

In a finite cyclic group, a subgroup `K ∌ ν` of index `n₁n₂` (`gcd(n₁,n₂)=1`) yields a subgroup of index `n₁`
or `n₂` not containing `ν` (`crt_step`). With `Low.indices_ii/iii` this gives the group part of
`lem:cj-d23-indices` (ii),(iii): if no subgroup avoiding `ν` has index `≤ 5` (resp. also `7`), none has index
dividing `60` (resp. `420`). `G = ℤ/q × ℤ/ℓ` of a `CoreJia.Model` is cyclic (`model_cyclic`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Shortcut.W8LOW.Low

/-- `{x | n•x ∈ K}` -/
def nsmulPre {G : Type*} [AddCommGroup G] (K : AddSubgroup G) (n : ℕ) : AddSubgroup G where
  carrier := {x | n • x ∈ K}
  zero_mem' := by simp
  add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, nsmul_add] at *; exact K.add_mem ha hb
  neg_mem' := fun ha => by simp only [Set.mem_setOf_eq] at *; rw [smul_neg]; exact K.neg_mem ha

theorem index_dvd_of_nsmul {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G] (K : AddSubgroup G) (n : ℕ)
    (h : ∀ x, n • x ∈ K) : K.index ∣ n := by
  have : IsAddCyclic (G ⧸ K) := isAddCyclic_of_surjective (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K)
  rw [AddSubgroup.index_eq_card, ← IsAddCyclic.exponent_eq_card]
  apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H x => rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact h x

/-- **CRT step** -/
theorem crt_step {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G] {ν : G} (K : AddSubgroup G)
    (hν : ν ∉ K) {n₁ n₂ : ℕ} (hc : Nat.Coprime n₁ n₂) (hn : K.index = n₁ * n₂) :
    (∃ K' : AddSubgroup G, ν ∉ K' ∧ K'.index = n₁) ∨ (∃ K' : AddSubgroup G, ν ∉ K' ∧ K'.index = n₂) := by
  set K₁ := nsmulPre K n₂
  set K₂ := nsmulPre K n₁
  have hK : K₁ ⊓ K₂ = K := by
    ext x
    simp only [AddSubgroup.mem_inf]
    constructor
    · rintro ⟨h1, h2⟩; exact mem_of_coprime hc h2 h1
    · intro hx; exact ⟨K.nsmul_mem hx _, K.nsmul_mem hx _⟩
  have hpos : K.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have h1 : K₁.index ∣ n₁ := index_dvd_of_nsmul K₁ n₁ fun x => by
    show n₂ • n₁ • x ∈ K
    rw [smul_smul, mul_comm, ← hn]; exact K.nsmul_index_mem x
  have h2 : K₂.index ∣ n₂ := index_dvd_of_nsmul K₂ n₂ fun x => by
    show n₁ • n₂ • x ∈ K
    rw [smul_smul, ← hn]; exact K.nsmul_index_mem x
  have hle : K.index ≤ K₁.index * K₂.index := hK ▸ AddSubgroup.index_inf_le (H := K₁) (K := K₂)
  have hn1 : 0 < n₁ := Nat.pos_of_ne_zero fun h => hpos (by rw [hn, h, zero_mul])
  have hn2 : 0 < n₂ := Nat.pos_of_ne_zero fun h => hpos (by rw [hn, h, mul_zero])
  have e1 := Nat.le_of_dvd hn1 h1
  have e2 := Nat.le_of_dvd hn2 h2
  have i1 : K₁.index = n₁ := by
    by_contra hne
    have : K₁.index < n₁ := lt_of_le_of_ne e1 hne
    have := Nat.mul_lt_mul_of_lt_of_le this e2 hn2
    omega
  have i2 : K₂.index = n₂ := by
    by_contra hne
    have : K₂.index < n₂ := lt_of_le_of_ne e2 hne
    have := Nat.mul_lt_mul_of_le_of_lt e1 this hn1
    omega
  by_cases hν1 : ν ∈ K₁
  · right
    refine ⟨K₂, fun hν2 => hν ?_, i2⟩
    rw [← hK]; exact ⟨hν1, hν2⟩
  · left; exact ⟨K₁, hν1, i1⟩

/-- "some subgroup avoiding `ν` has index `n`" -/
def BadIdx {G : Type*} [AddCommGroup G] (ν : G) (n : ℕ) : Prop := ∃ K : AddSubgroup G, ν ∉ K ∧ K.index = n

theorem badIdx_crt {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G] (ν : G) (a b : ℕ)
    (hc : Nat.Coprime a b) (h : BadIdx ν (a * b)) : BadIdx ν a ∨ BadIdx ν b := by
  obtain ⟨K, hν, hK⟩ := h
  exact crt_step K hν hc hK

/-- **lem:cj-d23-indices** (ii), group part -/
theorem indices_ii_group {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G] (ν : G)
    (hsmall : ∀ n : ℕ, n ≤ 5 → ¬BadIdx ν n) : ∀ n : ℕ, n ∣ 60 → ¬BadIdx ν n :=
  indices_ii (BadIdx ν) (badIdx_crt ν) hsmall

/-- **lem:cj-d23-indices** (iii), group part -/
theorem indices_iii_group {G : Type*} [AddCommGroup G] [Finite G] [IsAddCyclic G] (ν : G)
    (hsmall : ∀ n : ℕ, n ≤ 5 → ¬BadIdx ν n) (h7 : ¬BadIdx ν 7) : ∀ n : ℕ, n ∣ 420 → ¬BadIdx ν n :=
  indices_iii (BadIdx ν) (badIdx_crt ν) hsmall h7

/-- the grade-lift group of a model is cyclic -/
theorem model_cyclic {q ℓ : ℕ} [NeZero q] [NeZero ℓ] (X : CoreJia.Model q ℓ) : IsAddCyclic (ZMod q × ZMod ℓ) :=
  AddGroup.isAddCyclic_prod_iff.2 ⟨inferInstance, inferInstance, by simpa using X.coprime⟩

/-- **lem:cj-gate** (i), group part: if `ν ∉ K` and `ℓ ∤ [G:K]` then `K = K₁ × ℤ/ℓ` (membership depends only on
the first coordinate) and `(η,0) ∉ K`, i.e. `η ∉ K₁` -/
theorem gate_split {q ℓ : ℕ} [NeZero q] [NeZero ℓ] (X : CoreJia.Model q ℓ) (K : AddSubgroup (ZMod q × ZMod ℓ))
    (hν : ((X.eta, -1) : ZMod q × ZMod ℓ) ∉ K) (hl : ¬ ℓ ∣ K.index) :
    (∀ y : ZMod ℓ, ((0, y) : ZMod q × ZMod ℓ) ∈ K) ∧
    (∀ (g : ZMod q) (y : ZMod ℓ), ((g, y) : ZMod q × ZMod ℓ) ∈ K ↔ ((g, 0) : ZMod q × ZMod ℓ) ∈ K) ∧
    ((X.eta, 0) : ZMod q × ZMod ℓ) ∉ K := by
  have hc : Nat.Coprime K.index ℓ := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd X.prime]; exact hl
  have h0 : ∀ y : ZMod ℓ, ((0, y) : ZMod q × ZMod ℓ) ∈ K := fun y => by
    refine mem_of_coprime hc (K.nsmul_index_mem _) ?_
    have : ℓ • ((0, y) : ZMod q × ZMod ℓ) = 0 := by ext <;> simp
    rw [this]; exact K.zero_mem
  have hsplit : ∀ (g : ZMod q) (y : ZMod ℓ), ((g, y) : ZMod q × ZMod ℓ) ∈ K ↔ ((g, 0) : ZMod q × ZMod ℓ) ∈ K :=
    fun g y => by
      have e : ((g, y) : ZMod q × ZMod ℓ) = (g, 0) + (0, y) := by ext <;> simp
      rw [e]; exact ⟨fun h => by simpa using K.sub_mem h (h0 y), fun h => K.add_mem h (h0 y)⟩
  exact ⟨h0, hsplit, fun h => hν ((hsplit _ _).2 h)⟩

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.crt_step
#print axioms Shortcut.W8LOW.Low.indices_iii_group
#print axioms Shortcut.W8LOW.Low.model_cyclic
#print axioms Shortcut.W8LOW.Low.gate_split
