module
public import Leanify.ScalarR4.Aff
public import Leanify.ScalarR4.WordSound

@[expose] public section


/-! merged module `Leanify.ScalarR4.WordBranch` (cj_cluster): `Leanify.ScalarR4.Cover`, `Leanify.ScalarR4.WordBranch` -/

section
-- from `Leanify.ScalarR4.Cover`
set_option autoImplicit false

namespace Leanify.ScalarR4

inductive CTree where
  | leaf (k : ℕ) (duals : List Dual)
  | split (g : Aff) (l r : CTree)
  deriving Repr

/-- All constraints of `D` hold on `cell`, certified by `duals`. -/
def containOK (cell D : List Aff) : List Dual → Bool
  | [] => D.isEmpty
  | ls :: rest => match D with
    | [] => false
    | g :: D' => farkasOK cell g ls && containOK cell D' rest

theorem containOK_sound {cell : List Aff} {a t y : ℝ} (hc : domHolds cell a t y) :
    ∀ (D : List Aff) (ds : List Dual), containOK cell D ds = true → domHolds D a t y
  | [], _, _ => fun g hg => by simp at hg
  | g :: D', [], h => by simp [containOK] at h
  | g :: D', ls :: rest, h => by
    simp only [containOK, Bool.and_eq_true] at h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact farkasOK_sound h.1 hc
    · exact containOK_sound hc D' rest h.2 f hf

def CTree.ok (doms : List (List Aff)) : List Aff → CTree → Bool
  | cell, .leaf k ds => decide (k < doms.length) && containOK cell (doms.getD k []) ds
  | cell, .split g l r => CTree.ok doms (g :: cell) l && CTree.ok doms ((Aff.zero - g) :: cell) r

theorem CTree.sound (doms : List (List Aff)) {a t y : ℝ} :
    ∀ (cell : List Aff) (T : CTree), T.ok doms cell = true → domHolds cell a t y →
      ∃ k, ∃ hk : k < doms.length, domHolds (doms[k]) a t y
  | cell, .leaf k ds, h, hc => by
    simp only [CTree.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨k, h.1, ?_⟩
    have := containOK_sound hc _ ds h.2
    rwa [List.getD_eq_getElem _ _ h.1] at this
  | cell, .split g l r, h, hc => by
    simp only [CTree.ok, Bool.and_eq_true] at h
    rcases le_total 0 (g.ev a t y) with hg | hg
    · refine CTree.sound doms (g :: cell) l h.1 ?_
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hg
      · exact hc f hf
    · refine CTree.sound doms ((Aff.zero - g) :: cell) r h.2 ?_
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · simp only [Aff.ev_sub, Aff.ev_zero]; linarith
      · exact hc f hf

end Leanify.ScalarR4
end

section
-- from `Leanify.ScalarR4.WordBranch`
set_option autoImplicit false
noncomputable section

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-- All certificates are at cut `D` with bound at most `B`. -/
def certsDB (D B : ℚ) (l : List WCert) : Bool := l.all (fun c => c.d == D && decide (c.bound ≤ B))

theorem word_branch {D B : ℚ} {l : List WCert} (hok : ∀ c ∈ l, c.ok = true)
    (hdb : certsDB D B l = true) {T : CTree} {region : List Aff}
    (hT : T.ok (l.map WCert.dom) region = true)
    {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (hreg : domHolds region a τ 0) :
    intervalMass M D + intervalMass (Jset M) D ≤ B := by
  obtain ⟨k, hk, hdom⟩ := CTree.sound _ region T hT hreg
  rw [List.length_map] at hk
  have hc : l[k] ∈ l := List.getElem_mem hk
  rw [List.getElem_map] at hdom
  have hs := WCert.sound W l[k] (hok _ hc) hdom
  simp only [certsDB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdb
  obtain ⟨hd, hb⟩ := hdb _ hc
  rw [hd] at hs
  exact hs.trans (by exact_mod_cast hb)

end Leanify.ScalarR4
end
end
