module
public import Shortcut.W8T.R8General.Three.Test

@[expose] public section

/-! A tree not comparing v-values works simultaneously for every distinguished element. -/
set_option autoImplicit false
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General

def neutral : Rw → Bool
  | .vz _ => false
  | _ => true

def uniformTree : Tree → Bool
  | .wide _ d | .done d => d.terms.all fun t => neutral t.1
  | .left _ a b | .right _ a b => uniformTree a && uniformTree b

theorem neutralRun (C : Cfg) (z : ℕ) (a : Acc) (ts : List (Rw × ℕ))
    (h : ts.all (fun t => neutral t.1) = true) :
    run (rowOf {C with z := z}) a ts = run (rowOf C) a ts := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨r,m⟩ := t
    simp only [List.all_cons,Bool.and_eq_true] at h
    have he : rowOf {C with z := z} r = rowOf C r := by
      cases r <;> first | rfl | exact absurd h.1 (by simp [neutral])
    rw [run,run,he]
    cases rowOf C r with
    | none => rfl
    | some w => exact ih _ h.2

variable {n c z : ℕ} {Z G R H B : List ℕ}
theorem uniformTest (z' : ℕ) (e : Z.length ≠ 1) (t : Tree) (u : uniformTree t = true) :
    test n c Z z' G R H B t = test n c Z z G R H B t := by
  induction t generalizing G R H B with
  | wide p d =>
    let M := G.filter (fun i => p.keep.contains i)
    let C : Cfg := ⟨n,c,3,Z,Dof n c Z,z,M,G⟩
    have h := fun a => neutralRun {C with K := H} z' a d.terms u
    simp only [test,wideCheck,project,subtractRows_eq]
    dsimp only [C,M] at h
    rw [h]
    rfl
  | done d =>
    let M := G.filter (can n c Z G R B)
    let C : Cfg := ⟨n,c,3,Z,Dof n c Z,z,M,G⟩
    have h := fun a => neutralRun {C with K := H} z' a d.terms u
    simp only [test,terminal,fastPartners_eq,subtractRows_eq,pairCount,fixedCount,e,ite_false,project]
    dsimp only [C,M] at h
    rw [h]
    rfl
  | left i a b ia ib =>
    simp only [uniformTree,Bool.and_eq_true] at u
    rw [test,test,ia u.1,ib u.2]
  | right i a b ia ib =>
    simp only [uniformTree,Bool.and_eq_true] at u
    rw [test,test,ia u.1,ib u.2]

theorem uniformCert (a : Tree) (e : Z.length ≠ 1) (u : uniformTree a = true)
    (h : test n c Z 0 G R H B a = true) : Certified n c Z z G R H B :=
  .direct ((uniformTest z e a u).trans h)

end Shortcut.W8T.R8General.LB.Three
