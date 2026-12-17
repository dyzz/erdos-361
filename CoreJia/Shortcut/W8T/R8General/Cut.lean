module
public import Shortcut.W8T.R8General.LBMain

@[expose] public section


/-! A two-stage hereditary cut. If a partial half-class set already hits
c in 2Z + (m-2)(Z ∪ {0}), none of its extensions can occur.
After the first cut, apply the same test while growing L. -/
set_option autoImplicit false
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General

def admiss (n c m : ℕ) (Z : List ℕ) : Bool :=
  !hitZZ n c Z (mulSet n (0 :: Z) (m - 2))
def fronts (n c m : ℕ) : List (List ℕ) :=
  (grow (admiss n c m) [] (List.range n)).filter (zOK n c)

/-- Only membership in a sumset is observed. For one and two summands
list the attainable residues directly, without scanning the ambient group. -/
def sums (n : ℕ) (E : List ℕ) (t : ℕ) :=
  if n = 0 then mulSet n E t else
  if t = 1 then E.map (· % n) else
  if t = 2 then E.flatMap fun i => E.map fun j => (i+j)%n else
  mulSet n E t

theorem sums_mem (n : ℕ) (E : List ℕ) (t i : ℕ) :
    i ∈ sums n E t ↔ i ∈ mulSet n E t := by
  unfold sums
  split
  · rfl
  rename_i hn
  have pos : 0 < n := Nat.pos_of_ne_zero hn
  have one (j : ℕ) : j ∈ mulSet n E 1 ↔ ∃ e ∈ E, e%n = j := by
    rw [mem_mulSet]
    simp only [mulSet,List.mem_singleton,exists_eq_left,zero_add]
    exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,rfl⟩ := h;exact Nat.mod_lt _ pos,h⟩⟩
  split
  · subst t; rw [one,List.mem_map]
  split
  · subst t
    rw [mem_mulSet,List.mem_flatMap]
    simp only [List.mem_map,one]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨Nat.mod_lt _ pos,a%n,⟨a,ha,rfl⟩,b,hb,Nat.mod_add_mod _ _ _⟩
    · rintro ⟨_,_,⟨a,ha,rfl⟩,b,hb,h⟩
      exact ⟨a,ha,b,hb,by rwa [Nat.mod_add_mod] at h⟩
  · rfl

theorem hit_sums (n c : ℕ) (Z E : List ℕ) (t : ℕ) :
    hitZZ n c Z (sums n E t) = hitZZ n c Z (mulSet n E t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hitZZ,List.any_eq_true,sums_mem]

theorem prime_sums (n c : ℕ) (Z L E : List ℕ) (t : ℕ) :
    kPrime n c Z L (sums n E t) = kPrime n c Z L (mulSet n E t) := by
  unfold kPrime
  congr 1
  funext k
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,sums_mem]

def branch (n c m : ℕ) (Z G rest : List ℕ) : List Cfg :=
  (grow (fun A => !hitZZ n c Z (sums n (0 :: A) (m-2))) G rest).flatMap fun A =>
    let L := canon n A
    let K := kPrime n c Z L (sums n (0 :: L) (m - 3))
    Z.map fun z => (⟨n,c,m,Z,Dof n c Z,z,K,L⟩ : Cfg)

def fiber (n c m : ℕ) (Z : List ℕ) : List Cfg :=
  branch n c m Z Z ((Dof n c Z).filter fun i => !Z.contains i)

def Settled (cs : List Cfg) : Prop :=
  ∀ C ∈ cs, Setting C → ∀ y : ℕ → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 8) → Rows C y →
    (goal C).ev y + (const C : ℝ) ≤ 0

theorem both {n c m : ℕ} {Z G : List ℕ} {i : ℕ} {rest : List ℕ}
    (hn : Settled (branch n c m Z G rest))
    (hy : Settled (branch n c m Z (G ++ [i]) rest)) :
    Settled (branch n c m Z G (i :: rest)) := by
  unfold branch at *
  rw [grow]
  split
  · rw [List.flatMap_append]
    exact fun C h => (List.mem_append.mp h).elim (hn C) (hy C)
  · intro C h
    simp at h

theorem allCons {α : Type} {p : α → Prop} {a : α} {as : List α}
    (h : p a) (hs : ∀ x ∈ as, p x) : ∀ x ∈ a :: as, p x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs _ hx

theorem allNil {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x := by simp

theorem settle {cs : List Cfg} {ds : List (DCert Rw)} (hh : checkZip cs ds = true) : Settled cs := by
  intro C hc _ y hy0 hy8 hr
  obtain ⟨d,hd⟩ := checkZip_sound _ _ hh C hc
  exact dcheck_sound hd y hy0 (fun u hu j => by cases hu; exact_mod_cast hy8 j) hr

theorem front_mem {n c m : ℕ} {Z : List ℕ} {z : ℕ} {K L : List ℕ}
    (V : Valid n c m Z z K L) (hm : 4 ≤ m) : Z ∈ fronts n c m := by
  have hA : ∀ A B : List ℕ, (∀ x ∈ A, x ∈ B) → admiss n c m B = true → admiss n c m A = true := by
    intro A B hs hB
    simp only [admiss, Bool.not_eq_true'] at hB ⊢
    by_contra h
    rw [Bool.not_eq_false] at h
    have hx := hitZZ_mono (mulSet_mono (E := 0 :: A) (E' := 0 :: B) (fun x hx => by
      simpa using (List.mem_cons.mp hx).imp_right (hs x)) (m-2)) h
    simp only [hitZZ,List.any_eq_true] at hx
    obtain ⟨a,ha,b,hb,t,ht,he⟩ := hx
    have hh : hitZZ n c B (mulSet n (0 :: B) (m-2)) = true := by
      simp only [hitZZ,List.any_eq_true]
      exact ⟨a,hs _ ha,b,hs _ hb,t,ht,he⟩
    simp [hB] at hh
  have hz : admiss n c m Z = true := by
    simp only [admiss,Bool.not_eq_true']
    by_contra h
    rw [Bool.not_eq_false] at h
    have hx := hitZZ_mono (mulSet_mono (E := 0 :: Z) (E' := 0 :: L) (fun x hx => by
      simpa using (List.mem_cons.mp hx).imp_right (V.ZL x)) (m-2)) h
    rw [(V.m4 (by omega)).1] at hx
    contradiction
  have hf := List.mem_filter.mp (mem_zs V)
  exact List.mem_filter.mpr ⟨grow_complete _ hA _ [] Z (List.mem_sublists.mp hf.1) hz, hf.2⟩

theorem coreCut {n c m : ℕ} (hc : c < n) (hm : 4 ≤ m)
    (hchk : ∀ Z ∈ fronts n c m, Settled (fiber n c m Z))
    {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c m Z z K L)
    (y : ℕ → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy8 : ∀ j, y j ≤ 8)
    (hrows : ∀ d r, rowOf ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ d = some r → r.Holds y) :
    (goal ⟨n, c, m, Z, Dof n c Z, z, K, L⟩).ev y + (const ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ : ℝ) ≤ 0 := by
  obtain ⟨hhit, hKdef⟩ := V.m4 (by omega)
  have hKL : ∀ i ∈ K, i ∈ L := by
    intro i hi; rw [hKdef] at hi; exact List.mem_of_mem_filter hi
  have S := setting_of_valid V hc (by omega) hKL
  set D := Dof n c Z
  set T := L.filter fun i => !Z.contains i
  have hmemG : ∀ i, i ∈ Z ++ T ↔ i ∈ L := by
    intro i
    simp only [List.mem_append, T, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact V.ZL i h
      · exact h
    · intro h
      by_cases hi : i ∈ Z
      · exact Or.inl hi
      · exact Or.inr ⟨h, by simpa using hi⟩
  have hTsub : List.Sublist T (D.filter fun i => !Z.contains i) := by
    apply sublist_of_lt (V.Lsort.filter _) ((pairwise_Dof n c Z).filter _)
    intro i hi
    simp only [List.mem_filter] at hi ⊢
    exact ⟨mem_Dof.2 ⟨(V.LD i hi.1).1, inCZZ_false.2 (V.LD i hi.1).2⟩, hi.2⟩
  set P : List ℕ → Bool := fun G => !hitZZ n c Z (mulSet n (0 :: G) (m - 2)) with hPdef
  have hP : ∀ A B : List ℕ, (∀ x ∈ A, x ∈ B) → P B = true → P A = true := by
    intro A B hAB hB
    simp only [hPdef, Bool.not_eq_true'] at hB ⊢
    by_contra hA
    rw [Bool.not_eq_false] at hA
    have := hitZZ_mono (mulSet_mono (E := 0 :: A) (E' := 0 :: B) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hAB x hx)) (m - 2)) hA
    rw [hB] at this
    exact absurd this (by simp)
  have hPG : P (Z ++ T) = true := by
    simp only [hPdef, Bool.not_eq_true']
    rw [mulSet_congr (E' := 0 :: L) (fun x => by simp only [List.mem_cons, hmemG x])]
    exact hhit
  have hG := grow_complete P hP _ Z T hTsub hPG
  have hcan : canon n (Z ++ T) = L := by
    rw [canon_congr hmemG]; exact canon_eq V.Lsort S.Ln

  have hmem : (⟨n,c,m,Z,D,z,K,L⟩ : Cfg) ∈ fiber n c m Z := by
    unfold fiber branch
    simp only [hit_sums,prime_sums]
    refine List.mem_flatMap.mpr ⟨Z ++ T, hG, ?_⟩
    exact List.mem_map.mpr ⟨z,V.zZ, by simp only [hcan, ← hKdef,D]⟩
  exact hchk _ (front_mem V hm) _ hmem S y hy0 hy8 hrows

end Shortcut.W8T.R8General.LB
