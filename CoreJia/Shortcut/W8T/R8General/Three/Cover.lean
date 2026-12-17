module
public import Shortcut.W8T.R8General.Three.Sound
public import Shortcut.W8T.R8General.Three.Rows

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
noncomputable section
open Finset
namespace Shortcut.W8T.R8General.LB.Three
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c z : ℕ} {Z K L G R H B : List ℕ} {y : ℕ → ℝ}

def safe (n c : ℕ) (A : List ℕ) := (0::A).all fun x => !inCZZ n c A x

def faces (n c : ℕ) (G rest : List ℕ) :=
  ((grow (safe n c) G rest).filter (zOK n c)).flatMap fun Z => Z.map (Z, ·)

theorem findFace (V : Valid n c 3 Z z K L) : (Z,z) ∈ faces n c [] (List.range n) := by
  have anti : ∀ A B : List ℕ, (∀ i ∈ A, i ∈ B) → safe n c B = true → safe n c A = true := by
    intro A B sub h
    simp only [safe,List.all_eq_true,Bool.not_eq_true',inCZZ_false] at h ⊢
    intro i hi a ha b hb
    exact h i (List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right (sub i))) _ (sub a ha) _ (sub b hb)
  have vz := mem_zs V
  simp only [zs,List.mem_filter,List.mem_sublists] at vz
  have pass : safe n c Z = true := by
    simp only [safe,List.all_eq_true,Bool.not_eq_true',inCZZ_false]
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · intro a ha b hb;simpa using V.zeroD a ha b hb
    · exact (V.LD i (V.ZL _ h)).2
  apply List.mem_flatMap.mpr
  refine ⟨Z,List.mem_filter.mpr ⟨?_,vz.2⟩,List.mem_map.mpr ⟨z,V.zZ,rfl⟩⟩
  exact grow_complete _ anti _ [] Z vz.1 pass

abbrev Pair := List ℕ × ℕ
def checkPick (n c : ℕ) (reps : List Pair) (p : Pair) (j : ℕ × ℕ × ℕ) : Bool :=
  let u := j.1
  let v := j.2.1
  decide (1 < n ∧ c < n ∧ u*v%n = 1 ∧ u*c%n = c) &&
    reps[j.2.2]? == some (canon n (p.1.map (rot n u)), rot n u p.2)

def selectOK (n c : ℕ) (reps : List Pair) : List Pair → List (ℕ × ℕ × ℕ) → Bool
  | [], [] => true
  | p::ps,j::js => checkPick n c reps p j && selectOK n c reps ps js
  | _, _ => false

def Covered (n c : ℕ) (reps ps : List Pair) : Prop :=
  ∀ p ∈ ps, ∃ u v, UnitFix n c u v ∧ (canon n (p.1.map (rot n u)),rot n u p.2) ∈ reps

theorem select_sound {reps ps : List Pair} {js : List (ℕ × ℕ × ℕ)}
    (h : selectOK n c reps ps js = true) : Covered n c reps ps := by
  induction ps generalizing js with
  | nil => intro p hp;contradiction
  | cons a ps ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      rw [selectOK,Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl|ht
      · have hh := h.1
        simp only [checkPick,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
        exact ⟨j.1,j.2.1,⟨hh.1.1,hh.1.2.1,hh.1.2.2.1,hh.1.2.2.2⟩,List.mem_of_getElem? hh.2⟩
      · exact ih h.2 _ ht

theorem coverBoth {reps : List Pair} {i : ℕ}
    (a : Covered n c reps (faces n c G R)) (b : Covered n c reps (faces n c (G++[i]) R)) :
    Covered n c reps (faces n c G (i::R)) := by
  unfold faces
  rw [grow]
  split
  · rw [List.filter_append,List.flatMap_append]
    intro p hp
    exact (List.mem_append.mp hp).elim (a p) (b p)
  · intro p hp; simp at hp

theorem core {reps : List Pair} (cover : Covered n c reps (faces n c [] (List.range n)))
    (proved : ∀ p ∈ reps, Ticket n c p) (V : Valid n c 3 Z z K L) (y : ℕ → ℝ)
    (h0 : ∀ j, 0 ≤ y j) (h8 : ∀ j, y j ≤ 8) (hr : Rows (cfg n c Z z K L) y) :
    (goal (cfg n c Z z K L)).ev y + (const (cfg n c Z z K L) : ℝ) ≤ 0 := by
  obtain ⟨u,v,U,hrep⟩ := cover _ (findFace V)
  obtain ⟨hZK,hKL,av⟩ := V.m3 rfl
  let C := cfg n c Z z K L
  have S : Setting C := setting_of_valid V U.small le_rfl hKL
  let Z' := canon n (Z.map (rot n u))
  have P : Z'.Perm (Z.map (rot n u)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (U.nodup S.Znd S.Zn)).mpr
    intro i
    simp only [List.mem_filter,List.mem_range,List.contains_iff_mem]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact U.lt _
  rw [← U.same (C := C) S P rfl]
  have T : Ticket n c (Z',rot n u z) := proved _ hrep
  refine ticket_sound T (U.setting S P) ?_ ?_ ?_ (fun j => h0 _) (fun j => h8 _) (U.rows S P h0 hr)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (P.mem_iff.mp hi)
    exact List.mem_map_of_mem (hZK _ hj)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (U.Dmem P (V.LD _ hj).1).mpr (mem_Dof.mpr ⟨(V.LD _ hj).1,inCZZ_false.mpr (V.LD _ hj).2⟩)
  · intro a ha i hi j hj
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (P.mem_iff.mp ha)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
    exact mt U.sum3.mp (av _ hb _ hk _ hl)
#print axioms core
end Shortcut.W8T.R8General.LB.Three
