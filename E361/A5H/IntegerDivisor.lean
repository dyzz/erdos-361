module
public import A5H.IntegerMissing

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Erdos361.A5H

/-- The large-gcd branch of integer U: count actual multiples, with no
sumset-growth premise. -/
theorem prefix_divisor_count (K : AddSubmonoid ℕ) {u g : ℕ} (hg : 0<g)
    (hdiv : ∀ k∈(Finset.Icc 1 u).filter (fun k => k∈K),g∣k) :
    g*((Finset.Icc 1 u).filter (fun k => k∈K)).card≤u := by
  classical
  let A := (Finset.Icc 1 u).filter (fun k => k∈K)
  have hi : Set.InjOn (fun k : ℕ => k/g) (A : Set ℕ) := by
    intro x hx y hy he
    have hx' := Nat.mul_div_cancel' (hdiv x hx)
    have hy' := Nat.mul_div_cancel' (hdiv y hy)
    calc
      x=g*(x/g) := hx'.symm
      _ = g*(y/g) := congrArg (fun k => g*k) he
      _ = y := hy'
  have hs : A.image (fun k => k/g)⊆Finset.Icc 1 (u/g) := by
    rintro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hm : 1≤x ∧ x≤u := (Finset.mem_filter.mp hx).1 |> Finset.mem_Icc.mp
    have hgd : g≤x := Nat.le_of_dvd (by omega) (hdiv x hx)
    exact Finset.mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hg).mpr (by omega),Nat.div_le_div_right hm.2⟩
  have hc : A.card≤u/g := by
    calc
      A.card=(A.image (fun k => k/g)).card := (Finset.card_image_of_injOn hi).symm
      _ ≤ (Finset.Icc 1 (u/g)).card := Finset.card_le_card hs
      _ = u/g := by simp
  have hm := Nat.div_mul_le_self u g
  dsimp [A] at hc
  nlinarith

theorem integer_U_two_large_divisor (K : AddSubmonoid ℕ) {u g : ℕ}
    (hg : 3≤g) (hdiv : ∀ k∈(Finset.Icc 1 u).filter (fun k => k∈K),g∣k) :
    3*((Finset.Icc 1 u).filter (fun k => k∈K)).card≤u := by
  have hh := prefix_divisor_count K (by omega : 0<g) hdiv
  nlinarith

def scaledMonoid (K : AddSubmonoid ℕ) (g : ℕ) : AddSubmonoid ℕ where
  carrier := {k | g*k∈K}
  zero_mem' := by simpa using K.zero_mem
  add_mem' := by
    intro x y hx hy
    simpa [mul_add] using K.add_mem hx hy

theorem scaledMonoid_avoids (K : AddSubmonoid ℕ) {g N : ℕ}
    (hN : N∉K) (hg : g∣N) : N/g∉scaledMonoid K g := by
  intro h
  change g*(N/g)∈K at h
  rw [Nat.mul_div_cancel' hg] at h
  exact hN h

#print axioms prefix_divisor_count
#print axioms integer_U_two_large_divisor
#print axioms scaledMonoid_avoids
end Erdos361.A5H
