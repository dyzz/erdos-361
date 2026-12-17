module
public import Shortcut.W8LOW.Low.WinQuot

@[expose] public section


/-!
# Kneser counts in `ℤ/2p` for `lem:cj-doubleprime`

`p` an odd prime. The stabiliser of a nonempty `S ⊆ ℤ/2p` has order `1` or `2`, or contains all even classes
(`stab_alt`). Consequences used in the proof of `lem:cj-doubleprime` (elements written `2•t` are the even classes):
* `pair_growth`: `0 ∈ A ∩ B`, an even class `∉ A+B`, `|A| > i`, `|B| > j` ⇒ `|A+B| ≥ i+j+1-[i,j odd]`;
* `four_full`: `Z₁+Z₂+P+P'` contains every even class when `|Z₁|+|Z₂| ≥ t+1`, `|P|+|P'| ≥ 2p-t+2`;
* `double_card`: `|Z+Z| ≥ 2|Z|-1`;
* `four_big`: the threshold word `z+K+L+E`.
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise
open Finset

namespace Shortcut.W8T.Model
open Shortcut.W8LOW.Low

set_option linter.unusedSectionVars false

variable {p : ℕ} [NeZero (2 * p)]

theorem card_stab (S : Finset (ZMod (2 * p))) (hS : S.Nonempty) :
    Nat.card (AddAction.stabilizer (ZMod (2 * p)) (S : Set (ZMod (2 * p)))) = S.addStab.card := by
  have h : Nat.card ((AddAction.stabilizer (ZMod (2 * p)) (S : Set (ZMod (2 * p))) : Set (ZMod (2 * p)))) =
      S.addStab.card := by
    rw [← Finset.coe_addStab hS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact h

theorem stab_alt (hp : p.Prime) (S : Finset (ZMod (2 * p))) (hS : S.Nonempty) :
    (S.addStab.card = 1 ∨ S.addStab.card = 2) ∨ ∀ s ∈ S, ∀ t : ZMod (2 * p), s + 2 • t ∈ S := by
  have hc := Finset.coe_addStab hS
  set J := AddAction.stabilizer (ZMod (2 * p)) (S : Set (ZMod (2 * p)))
  have hJ : Nat.card J = S.addStab.card := card_stab S hS
  have hmul := J.card_mul_index
  rw [Nat.card_zmod, hJ] at hmul
  by_cases hdiv : p ∣ S.addStab.card
  · right
    obtain ⟨m, hm⟩ := hdiv
    rw [hm] at hmul
    have h2 : m * J.index = 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← mul_assoc]; linarith)
    have hi : J.index ∣ 2 := ⟨m, by linarith⟩
    intro s hs t
    have ht : 2 • t ∈ J := by
      obtain ⟨r, hr⟩ := hi
      have e : 2 • t = r • (J.index • t) := by rw [← mul_nsmul, ← hr]
      rw [e]
      exact J.nsmul_mem (J.nsmul_index_mem t) r
    have ht' : 2 • t ∈ S.addStab := by
      have : 2 • t ∈ (S.addStab : Set (ZMod (2 * p))) := by rw [hc]; exact ht
      exact this
    rw [← Finset.add_addStab S]
    exact Finset.add_mem_add hs ht'
  · left
    have hd : S.addStab.card ∣ 2 := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hdiv)).dvd_of_dvd_mul_right
      ⟨J.index, hmul.symm⟩
    exact (Nat.dvd_prime Nat.prime_two).1 hd

theorem le_card_add_stab {X S : Finset (ZMod (2 * p))} (hS : S.Nonempty) : X.card ≤ (X + S.addStab).card :=
  Finset.card_le_card (Finset.subset_add_left X hS.zero_mem_addStab)

theorem pair_growth (hp : p.Prime) {A B : Finset (ZMod (2 * p))} (hA : 0 ∈ A) (hB : 0 ∈ B) {t : ZMod (2 * p)}
    (ht : 2 • t ∉ A + B) {i j : ℕ} (hi : i + 1 ≤ A.card) (hj : j + 1 ≤ B.card) :
    i + j + 1 - (i % 2) * (j % 2) ≤ (A + B).card := by
  have h0 : (0 : ZMod (2 * p)) ∈ A + B := by simpa using Finset.add_mem_add hA hB
  have hS : (A + B).Nonempty := ⟨0, h0⟩
  have hk := kneserL [A, B] (by simp) (by simp [Finset.nonempty_of_ne_empty, Finset.ne_empty_of_mem hA,
    Finset.ne_empty_of_mem hB])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
    List.length_nil] at hk
  have h1 := le_card_add_stab (X := A) hS
  have h2 := le_card_add_stab (X := B) hS
  have d1 := Finset.card_addStab_dvd_card_add_addStab A (A + B)
  have d2 := Finset.card_addStab_dvd_card_add_addStab B (A + B)
  rcases stab_alt hp _ hS with (h | h) | h
  · rw [h] at hk; omega
  · rw [h] at hk d1 d2
    rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;> rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;>
      rw [hi2, hj2] <;> omega
  · exact absurd (by simpa using h 0 h0 t) ht

/-- injectivity mod `p` doubles the size in the order-2 quotient -/
theorem inj_card {Z S : Finset (ZMod (2 * p))} (hS : S.Nonempty) (h2 : S.addStab.card = 2)
    (hinj : ∀ z ∈ Z, ∀ z' ∈ Z, z.val % p = z'.val % p → z = z') : (Z + S.addStab).card = 2 * Z.card := by
  have hc := Finset.coe_addStab hS
  set J := AddAction.stabilizer (ZMod (2 * p)) (S : Set (ZMod (2 * p)))
  have hJ : Nat.card J = 2 := (card_stab S hS).trans h2
  have h2J : ∀ k ∈ S.addStab, 2 • k = 0 := by
    intro k hk
    have hkJ : k ∈ J := by
      have : k ∈ (S.addStab : Set (ZMod (2 * p))) := hk
      rwa [hc] at this
    have := card_nsmul_eq_zero' (G := J) (x := ⟨k, hkJ⟩)
    rw [hJ] at this
    exact congrArg Subtype.val this
  rw [Finset.card_add_iff.2 ?_, h2, mul_comm]
  intro x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := Set.mem_prod.1 hx
  obtain ⟨hy1, hy2⟩ := Set.mem_prod.1 hy
  simp only at hxy
  have e2 : 2 • x.1 = 2 • y.1 := by
    have := congrArg (2 • ·) hxy
    simpa [smul_add, h2J _ hx2, h2J _ hy2] using this
  have hv : x.1.val % p = y.1.val % p := by
    have : ((2 * x.1.val : ℕ) : ZMod (2 * p)) = ((2 * y.1.val : ℕ) : ZMod (2 * p)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; simpa [two_mul, two_nsmul] using e2
    rw [ZMod.natCast_eq_natCast_iff] at this
    exact Nat.ModEq.mul_left_cancel' (by norm_num) this
  have e1 := hinj _ hx1 _ hy1 hv
  exact Prod.ext e1 (by rw [e1] at hxy; exact add_left_cancel hxy)

theorem univ_of_card {S : Finset (ZMod (2 * p))} (h : 2 * p ≤ S.card) (x : ZMod (2 * p)) : x ∈ S := by
  have : S = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm (by simpa using S.card_le_univ)
    (by rw [ZMod.card]; exact h))
  rw [this]; exact Finset.mem_univ _

theorem four_full (hp : p.Prime) (hp2 : p % 2 = 1) {Z Z1 Z2 P P' : Finset (ZMod (2 * p))} (h1Z : Z1 ⊆ Z) (h2Z : Z2 ⊆ Z)
    (hinj : ∀ z ∈ Z, ∀ z' ∈ Z, z.val % p = z'.val % p → z = z') {z : ZMod (2 * p)} (hz1 : z ∈ Z1) (hz2 : z ∈ Z2)
    (hP : 0 ∈ P) (hP' : 0 ∈ P') {t i j : ℕ} (ht1 : 1 ≤ t) (hZ : t + 1 ≤ Z1.card + Z2.card) (hi : i + 1 ≤ P.card)
    (hj : j + 1 ≤ P'.card) (hij : i + j + t = 2 * p) {c s : ZMod (2 * p)} (hc : c = 2 • s) :
    c ∈ Z1 + Z2 + P + P' := by
  by_contra hcS
  have h0 : z + z + 0 + 0 ∈ Z1 + Z2 + P + P' :=
    Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add hz1 hz2) hP) hP'
  have hS : (Z1 + Z2 + P + P').Nonempty := ⟨_, h0⟩
  have hk := kneserL [Z1, Z2, P, P'] (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro X (rfl | rfl | rfl | rfl)
    exacts [⟨_, hz1⟩, ⟨_, hz2⟩, ⟨_, hP⟩, ⟨_, hP'⟩])
  have e : Z1 + (Z2 + (P + P')) = Z1 + Z2 + P + P' := by simp only [add_assoc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
    List.length_nil, e] at hk
  have hlt : (Z1 + Z2 + P + P').card < 2 * p := by
    by_contra h
    exact hcS (univ_of_card (not_lt.1 h) c)
  have q1 := le_card_add_stab (X := Z1) hS
  have q2 := le_card_add_stab (X := Z2) hS
  have q3 := le_card_add_stab (X := P) hS
  have q4 := le_card_add_stab (X := P') hS
  have d3 := Finset.card_addStab_dvd_card_add_addStab P (Z1 + Z2 + P + P')
  have d4 := Finset.card_addStab_dvd_card_add_addStab P' (Z1 + Z2 + P + P')
  have d5 : (Z1 + Z2 + P + P').addStab.card ∣ (Z1 + Z2 + P + P').card := by
    have := Finset.card_addStab_dvd_card_add_addStab (Z1 + Z2 + P + P') (Z1 + Z2 + P + P')
    rwa [Finset.add_addStab] at this
  rcases stab_alt hp _ hS with (h | h) | h
  · rw [h] at hk; omega
  · have r1 := inj_card hS h (fun a ha b hb => hinj a (h1Z ha) b (h1Z hb))
    have r2 := inj_card hS h (fun a ha b hb => hinj a (h2Z ha) b (h2Z hb))
    rw [h] at hk d3 d4 d5
    rw [r1, r2] at hk
    omega
  · apply hcS
    have := h _ h0 (s - z)
    rwa [show z + z + 0 + 0 + 2 • (s - z) = c by rw [hc, smul_sub, two_nsmul z]; abel] at this

theorem double_card (hp : p.Prime) {Z : Finset (ZMod (2 * p))}
    (hinj : ∀ z ∈ Z, ∀ z' ∈ Z, z.val % p = z'.val % p → z = z') (hZ : Z.Nonempty) {c s : ZMod (2 * p)}
    (hc : c = 2 • s) (hcZ : c ∉ Z + Z) : 2 * Z.card ≤ (Z + Z).card + 1 := by
  obtain ⟨z, hz⟩ := hZ
  have h0 : z + z ∈ Z + Z := Finset.add_mem_add hz hz
  have hS : (Z + Z).Nonempty := ⟨_, h0⟩
  have hk := kneserL [Z, Z] (by simp) (by simp [Finset.nonempty_of_ne_empty, Finset.ne_empty_of_mem hz])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
    List.length_nil] at hk
  have q1 := le_card_add_stab (X := Z) hS
  have hpos : 0 < Z.card := Finset.card_pos.2 ⟨z, hz⟩
  rcases stab_alt hp _ hS with (h | h) | h
  · rw [h] at hk; omega
  · have r1 := inj_card hS h hinj
    rw [h, r1] at hk; omega
  · exfalso; apply hcZ
    have := h _ h0 (s - z)
    rwa [show z + z + 2 • (s - z) = c by rw [hc, smul_sub, two_nsmul z]; abel] at this

/-- the threshold word: `c ∉ z + K + L + E` is impossible when `|K|+|L|+|E| ≥ 2p+3`, unless `L` and `E` are disjoint -/
theorem four_big (hp : p.Prime) (hp2 : p % 2 = 1) {K L E : Finset (ZMod (2 * p))} {z : ZMod (2 * p)} (hzK : z ∈ K)
    (hzL : z ∈ L) (h0 : 0 ∈ E) (hcard : 2 * p + 3 ≤ K.card + L.card + E.card) {y : ZMod (2 * p)} (hyL : y ∈ L)
    (hyE : y ∈ E) {c s : ZMod (2 * p)} (hc : c = 2 • s) : c ∈ {z} + K + L + E := by
  by_contra hcS
  have hm : ∀ k ∈ K, ∀ l ∈ L, ∀ e ∈ E, z + k + l + e ∈ {z} + K + L + E := fun k hk l hl e he =>
    Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add (Finset.mem_singleton_self z) hk) hl) he
  have hS : ({z} + K + L + E).Nonempty := ⟨_, hm z hzK z hzL 0 h0⟩
  have hk := kneserL [{z}, K, L, E] (by simp) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro X (rfl | rfl | rfl | rfl)
    exacts [⟨_, Finset.mem_singleton_self z⟩, ⟨_, hzK⟩, ⟨_, hzL⟩, ⟨_, h0⟩])
  have e : {z} + (K + (L + E)) = {z} + K + L + E := by simp only [add_assoc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
    List.length_nil, e] at hk
  have hlt : ({z} + K + L + E).card < 2 * p := by
    by_contra h
    exact hcS (univ_of_card (not_lt.1 h) c)
  have q1 := le_card_add_stab (X := {z}) hS
  rw [Finset.card_singleton] at q1
  have q2 := le_card_add_stab (X := K) hS
  have q3 := le_card_add_stab (X := L) hS
  have q4 := le_card_add_stab (X := E) hS
  have d1 := Finset.card_addStab_dvd_card_add_addStab {z} ({z} + K + L + E)
  have d2 := Finset.card_addStab_dvd_card_add_addStab K ({z} + K + L + E)
  have d3 := Finset.card_addStab_dvd_card_add_addStab L ({z} + K + L + E)
  have d4 := Finset.card_addStab_dvd_card_add_addStab E ({z} + K + L + E)
  rcases stab_alt hp _ hS with (h | h) | h
  · rw [h] at hk; omega
  · rw [h] at hk d1 d2 d3 d4; omega
  · apply hcS
    -- `2z + y` and `2z + z` are in the sum set with `y ∈ L ∩ E`: `z+z+y+y = 2(z+y)`
    have := h _ (hm z hzK y hyL y hyE) (s - z - y)
    rwa [show z + z + y + y + 2 • (s - z - y) = c by
      rw [hc, smul_sub, smul_sub, two_nsmul z, two_nsmul y]; abel] at this

end Shortcut.W8T.Model

#print axioms Shortcut.W8T.Model.four_full
#print axioms Shortcut.W8T.Model.four_big
