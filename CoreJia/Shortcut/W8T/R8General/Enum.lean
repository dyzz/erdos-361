module
public import Shortcut.W8T.Kernel

@[expose] public section

-- Shortcut.W8T.R8General.Defs
section
/-! # W8T: the linear systems of Lemma 8.179 / Proposition 8.193 (r8general.py), as descriptor rows

For a configuration `(n, c, m, Z, D, z, K, L)` (`K = K'` of the text when `m ≥ 4`), the variables are
`h = 0, x = 1, B = 2`, `w_j = j + 2` (`1 ≤ j < n`; `w_0 = 0` is not a variable) and `v_y = n + 2 + (index of y in Z)`.
`rowOf C` lists exactly the rows of `linear(n,c,m,Z,D,z,K,L)` of r8general.py; the goal is `6·R`.
All variables lie in `[0,8]` (r8general.py `verify`: positive residual coefficients cost 8 times). -/

set_option autoImplicit false

namespace Shortcut.W8T.R8General
open Shortcut.W8T.Z

/-- a configuration (lists sorted increasingly, as in r8general.py) -/
structure Cfg where
  n : ℕ
  c : ℕ
  m : ℕ
  Z : List ℕ
  D : List ℕ
  z : ℕ
  K : List ℕ
  L : List ℕ
deriving Repr, DecidableEq

namespace Cfg
/-- `W(j)`: the variable of the class `j mod n` (`none` for the class `0`) -/
def W (C : Cfg) (j : ℕ) : Option ℕ := if j % C.n = 0 then none else some (j % C.n + 2)
/-- `v_y` -/
def v (C : Cfg) (y : ℕ) : ℕ := C.n + 2 + C.Z.idxOf y
/-- `(c - a) mod n` for a class sum `a` -/
def sub (C : Cfg) (a : ℕ) : ℕ := (C.c + C.n * (a + 1) - a) % C.n
/-- the shift set `{c - y - i - j : i ∈ (K if m = 3 else Z), j ∈ L}` -/
def shiftSet (C : Cfg) (y : ℕ) : List ℕ :=
  ((if C.m = 3 then C.K else C.Z).flatMap fun i => C.L.map fun j => C.sub (y + i + j))
end Cfg

/-- `c·W(j)` as a (sorted) form -/
def wTerm (C : Cfg) (j : ℕ) (k : ℤ) : Form := match C.W j with | none => [] | some i => [(i, k)]

/-- the row families of `linear` -/
inductive Rw
  /-- `h ≥ m` -/
  | hlo
  /-- `h ≤ m+1` -/
  | hhi
  /-- `x ≤ 1/2` -/
  | xhalf
  /-- `nB ≥ 1` -/
  | bn
  /-- `m = 3`: `79B ≥ 14` -/
  | b79
  /-- `m = 3`: `4B ≥ 4 - h` -/
  | bq
  /-- `m = 3`: `138B ≥ 28 - h` -/
  | b138
  /-- `m ≥ 4`: `(m+1)(m+2)B ≥ h` -/
  | bm1
  /-- `m ≥ 4`: `(m+1)B ≥ m+1-h` -/
  | bm2
  /-- `w_i ≥ x`, `1 ≤ i < n` -/
  | xw (i : ℕ)
  /-- `w_i ≥ 1`, `i ∉ D` -/
  | wge (i : ℕ)
  /-- `w_i ≤ 1`, `i ∈ L` (`b_i ≤ 1`) -/
  | wle (i : ℕ)
  /-- subadditivity `w_{i+j} ≤ w_i + w_j`, `1 ≤ i ≤ j < n`, `i + j ≠ n` -/
  | sub (i j : ℕ)
  /-- `v_y ≤ v_z`, `y ∈ Z`, `y ≠ z` -/
  | vz (y : ℕ)
  /-- `v_y ≤ 1 - x/2 - b_y`, `y ∈ Z` -/
  | vb (y : ℕ)
  /-- `w_{c-y-j} ≥ h + x - 2 + v_y + v_j`, `y ≤ j` in `Z` -/
  | vpair (y j : ℕ)
  /-- `w_s ≥ h + x - 3 + v_y`, `y ∈ Z`, `s` in the shift set of `y` -/
  | vshift (y s : ℕ)
deriving Repr

/-- the row of a descriptor (`none` if it is not a row of `linear`) -/
def rowOf (C : Cfg) : Rw → Option Ineq
  | .hlo => some ⟨[(0, -1)], -(C.m : ℤ)⟩
  | .hhi => some ⟨[(0, 1)], (C.m : ℤ) + 1⟩
  | .xhalf => some ⟨[(1, 2)], 1⟩
  | .bn => some ⟨[(2, -(C.n : ℤ))], -1⟩
  | .b79 => if C.m = 3 then some ⟨[(2, -79)], -14⟩ else none
  | .bq => if C.m = 3 then some ⟨[(0, -1), (2, -4)], -4⟩ else none
  | .b138 => if C.m = 3 then some ⟨[(0, -1), (2, -138)], -28⟩ else none
  | .bm1 => if C.m = 3 then none else some ⟨[(0, 1), (2, -(((C.m + 1) * (C.m + 2) : ℕ) : ℤ))], 0⟩
  | .bm2 => if C.m = 3 then none else some ⟨[(0, -1), (2, -((C.m : ℤ) + 1))], -(C.m : ℤ) - 1⟩
  | .xw i => if 1 ≤ i ∧ i < C.n then some ⟨[(1, 1), (i + 2, -1)], 0⟩ else none
  | .wge i => if 1 ≤ i ∧ i < C.n ∧ i ∉ C.D then some ⟨[(i + 2, -1)], -1⟩ else none
  | .wle i => if 1 ≤ i ∧ i < C.n ∧ i ∈ C.L then some ⟨[(i + 2, 1)], 1⟩ else none
  | .sub i j =>
      if 1 ≤ i ∧ i ≤ j ∧ j < C.n ∧ i + j ≠ C.n then
        let ij : Form := if i = j then [(i + 2, -2)] else [(i + 2, -1), (j + 2, -1)]
        if i + j < C.n then some ⟨ij ++ [(i + j + 2, 1)], 0⟩
        else some ⟨[(i + j - C.n + 2, 1)] ++ ij, 0⟩
      else none
  | .vz y => if y ∈ C.Z ∧ y ≠ C.z then
      some ⟨if C.v y < C.v C.z then [(C.v y, 1), (C.v C.z, -1)] else [(C.v C.z, -1), (C.v y, 1)], 0⟩ else none
  | .vb y => if y ∈ C.Z then
      (if y = 0 then some ⟨[(1, 3), (C.v y, 2)], 2⟩ else some ⟨[(1, 1)] ++ wTerm C y 2 ++ [(C.v y, 2)], 2⟩)
    else none
  | .vpair y j => if y ∈ C.Z ∧ j ∈ C.Z ∧ y ≤ j then
      some ⟨[(0, 1), (1, 1)] ++ wTerm C (C.sub (y + j)) (-1) ++
        (if y = j then [(C.v y, 2)] else [(C.v y, 1), (C.v j, 1)]), 2⟩
    else none
  | .vshift y s => if y ∈ C.Z ∧ s ∈ C.shiftSet y then
      some ⟨[(0, 1), (1, 1)] ++ wTerm C s (-1) ++ [(C.v y, 1)], 3⟩
    else none

/-- the goal form `6·R` without the constant: `-36nB + (8l+|D|)x + 18∑_Z v_y - 6∑_L (2+[i∈K]) b_i` -/
def goal (C : Cfg) : Form :=
  let a0 : ℤ := if 0 ∈ C.L then 6 * (2 + if 0 ∈ C.K then 1 else 0) else 0
  [(1, 8 * (C.L.length : ℤ) + C.D.length - a0), (2, -36 * (C.n : ℤ))] ++
  ((C.L.filter (· ≠ 0)).map fun i => (i + 2, -6 * (2 + if i ∈ C.K then 1 else 0))) ++
  C.Z.map fun y => (C.v y, 18)

/-- the constant `6(|K| + 2|L|)` -/
def const (C : Cfg) : ℤ := 6 * ((C.K.length : ℤ) + 2 * C.L.length)




end Shortcut.W8T.R8General
end

-- Shortcut.W8T.R8General.Enum
section
/-! # W8T: complete enumeration of the configurations of 8.179 / 8.193 (no symmetry reduction, no pruning)

`Valid n c m Z z K L` is the list of combinatorial facts of the proof of 8.179/8.193 about the half-full
classes `Z`, the chosen `z`, and the threshold sets `K ⊆ L` (`K = K'` for `m ≥ 4`), on `Q = ℤ/n` with
target `c`:
* `1 ≤ |Z| ≤ n/2`; `Z` injective mod `n/2` when `(n,c) = (16,4), (18,6)`;
* `0 ∈ D` and `Z ⊆ K ⊆ L ⊆ D`, where `D = Q \ (c - Z - Z)`;
* `m = 3`: `c ∉ Z + K + L`;
* `m ≥ 4`: `c ∉ 2Z + (m-2)E` with `E = L ∪ {0}`, and `K = L \ (c - Z - L - (m-3)E)`.
`enum n c m` lists every such configuration (`mem_enum`), and `checkEnum` verifies one LP certificate per
listed configuration, in order. -/

set_option autoImplicit false

namespace Shortcut.W8T.R8General
open Shortcut.W8T.Z

/-- `i ∈ c - Z - Z` -/
def inCZZ (n c : ℕ) (Z : List ℕ) (i : ℕ) : Bool := Z.any fun a => Z.any fun b => (a + b + i) % n == c

/-- `D = ℤ/n \ (c - Z - Z)` as a sorted list -/
def Dof (n c : ℕ) (Z : List ℕ) : List ℕ := (List.range n).filter fun i => !inCZZ n c Z i

/-- the injectivity condition mod `n/2` -/
def injOK (n c : ℕ) (Z : List ℕ) : Bool :=
  if (n = 16 ∨ n = 18) ∧ c ≠ 8 then decide (Z.map (· % (n / 2))).Nodup else true

/-- admissible half-full class sets -/
def zOK (n c : ℕ) (Z : List ℕ) : Bool :=
  decide (1 ≤ Z.length) && decide (2 * Z.length ≤ n) && injOK n c Z &&
  Z.all (fun y => !inCZZ n c Z y) && !inCZZ n c Z 0

/-- `A ⊆ B` -/
def subB (A B : List ℕ) : Bool := A.all fun a => B.contains a

/-- `c ∉ Z + K + L` -/
def avoid3 (n c : ℕ) (Z K L : List ℕ) : Bool := Z.all fun y => K.all fun k => L.all fun l => (y + k + l) % n != c

/-- `t·E` (with `0·E = {0}`) as a sorted list of classes -/
def mulSet (n : ℕ) (E : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | t + 1 => let A := mulSet n E t; (List.range n).filter fun s => A.any fun a => E.any fun b => (a + b) % n == s

/-- `c ∈ 2Z + S` -/
def hitZZ (n c : ℕ) (Z S : List ℕ) : Bool := Z.any fun a => Z.any fun b => S.any fun s => (a + b + s) % n == c

/-- `K' = L \ (c - Z - L - S)` -/
def kPrime (n c : ℕ) (Z L S : List ℕ) : List ℕ :=
  L.filter fun k => !(Z.any fun y => L.any fun j => S.any fun s => (y + j + s + k) % n == c)

/-- the configurations of one `(n, c, m)` -/
def enum (n c m : ℕ) : List Cfg :=
  ((List.range n).sublists.filter (zOK n c)).flatMap fun Z =>
    let D := Dof n c Z
    (D.sublists.filter fun L => subB Z L).flatMap fun L =>
      if m = 3 then
        (L.sublists.filter fun K => subB Z K && avoid3 n c Z K L).flatMap fun K =>
          Z.map fun z => (⟨n, c, m, Z, D, z, K, L⟩ : Cfg)
      else
        let E := 0 :: L
        if hitZZ n c Z (mulSet n E (m - 2)) then [] else
          Z.map fun z => (⟨n, c, m, Z, D, z, kPrime n c Z L (mulSet n E (m - 3)), L⟩ : Cfg)

/-- one certificate per listed configuration, in order -/
def checkZip : List Cfg → List (DCert Rw) → Bool
  | [], [] => true
  | C :: cs, d :: ds => dcheck (rowOf C) (goal C) (const C) (some 8) d && checkZip cs ds
  | _, _ => false

theorem checkZip_sound : ∀ (cs : List Cfg) (ds : List (DCert Rw)), checkZip cs ds = true →
    ∀ C ∈ cs, ∃ d, dcheck (rowOf C) (goal C) (const C) (some 8) d = true
  | [], [], _ => by simp
  | C :: cs, d :: ds, h => by
    simp only [checkZip, Bool.and_eq_true] at h
    intro C' hC'
    rcases List.mem_cons.1 hC' with rfl | hm
    · exact ⟨d, h.1⟩
    · exact checkZip_sound cs ds h.2 C' hm
  | [], _ :: _, h => by simp [checkZip] at h
  | _ :: _, [], h => by simp [checkZip] at h

/-- the mathematical conditions on a configuration -/
structure Valid (n c m : ℕ) (Z : List ℕ) (z : ℕ) (K L : List ℕ) : Prop where
  Zsort : Z.Pairwise (· < ·)
  Ksort : K.Pairwise (· < ·)
  Lsort : L.Pairwise (· < ·)
  zZ : z ∈ Z
  card1 : 1 ≤ Z.length
  card2 : 2 * Z.length ≤ n
  inj : (n = 16 ∨ n = 18) → c ≠ 8 → (Z.map (· % (n / 2))).Nodup
  zeroD : ∀ a ∈ Z, ∀ b ∈ Z, (a + b) % n ≠ c
  ZL : ∀ y ∈ Z, y ∈ L
  LD : ∀ y ∈ L, y < n ∧ ∀ a ∈ Z, ∀ b ∈ Z, (a + b + y) % n ≠ c
  m3 : m = 3 → (∀ y ∈ Z, y ∈ K) ∧ (∀ k ∈ K, k ∈ L) ∧ ∀ y ∈ Z, ∀ k ∈ K, ∀ l ∈ L, (y + k + l) % n ≠ c
  m4 : m ≠ 3 → hitZZ n c Z (mulSet n (0 :: L) (m - 2)) = false ∧ K = kPrime n c Z L (mulSet n (0 :: L) (m - 3))

theorem sublist_of_lt {l₁ l₂ : List ℕ} (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hs : ∀ x ∈ l₁, x ∈ l₂) : List.Sublist l₁ l₂ :=
  List.sublist_of_subperm_of_pairwise (List.Nodup.subperm (h1.imp ne_of_lt) hs) h1 h2

theorem pairwise_Dof (n c : ℕ) (Z : List ℕ) : (Dof n c Z).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_Dof {n c : ℕ} {Z : List ℕ} {y : ℕ} : y ∈ Dof n c Z ↔ y < n ∧ inCZZ n c Z y = false := by
  simp [Dof]

theorem inCZZ_false {n c : ℕ} {Z : List ℕ} {y : ℕ} :
    inCZZ n c Z y = false ↔ ∀ a ∈ Z, ∀ b ∈ Z, (a + b + y) % n ≠ c := by
  simp [inCZZ]

/-- every valid configuration is listed -/
theorem mem_enum {n c m : ℕ} {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c m Z z K L) :
    (⟨n, c, m, Z, Dof n c Z, z, K, L⟩ : Cfg) ∈ enum n c m := by
  have hZn : ∀ y ∈ Z, y < n := fun y hy => (V.LD y (V.ZL y hy)).1
  have hZ : Z ∈ (List.range n).sublists.filter (zOK n c) := by
    rw [List.mem_filter, List.mem_sublists]
    refine ⟨sublist_of_lt V.Zsort List.pairwise_lt_range (fun y hy => List.mem_range.2 (hZn y hy)), ?_⟩
    simp only [zOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨V.card1, V.card2⟩, ?_⟩, ?_⟩, ?_⟩
    · unfold injOK
      split_ifs with h
      · exact decide_eq_true (V.inj h.1 h.2)
      · rfl
    · intro y hy; exact inCZZ_false.2 (V.LD y (V.ZL y hy)).2
    · exact inCZZ_false.2 (fun a ha b hb => by simpa using V.zeroD a ha b hb)
  have hL : L ∈ (Dof n c Z).sublists.filter fun L => subB Z L := by
    rw [List.mem_filter, List.mem_sublists]
    refine ⟨sublist_of_lt V.Lsort (pairwise_Dof n c Z) (fun y hy => mem_Dof.2 ⟨(V.LD y hy).1,
      inCZZ_false.2 (V.LD y hy).2⟩), ?_⟩
    simp only [subB, List.all_eq_true, List.contains_iff_mem]
    exact V.ZL
  unfold enum
  rw [List.mem_flatMap]
  refine ⟨Z, hZ, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨L, hL, ?_⟩
  by_cases hm : m = 3
  · obtain ⟨hZK, hKL, hav⟩ := V.m3 hm
    simp only [hm, if_true]
    rw [List.mem_flatMap]
    refine ⟨K, ?_, ?_⟩
    · rw [List.mem_filter, List.mem_sublists]
      refine ⟨sublist_of_lt V.Ksort V.Lsort hKL, ?_⟩
      simp only [subB, avoid3, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq]
      exact ⟨hZK, fun y hy k hk l hl => hav y hy k hk l hl⟩
    · exact List.mem_map.2 ⟨z, V.zZ, rfl⟩
  · obtain ⟨hhit, hK⟩ := V.m4 hm
    simp only [hm, if_false, hhit, Bool.false_eq_true]
    subst hK
    exact List.mem_map.2 ⟨z, V.zZ, rfl⟩

/-- The scalar core of 8.179 / 8.193 for one `(n, c, m)` whose enumeration is certified:
for every valid configuration, every point of `[0,8]^vars` satisfying the rows has `6R ≤ 0`. -/
theorem core_of_checkZip {n c m : ℕ} {ds : List (DCert Rw)} (hchk : checkZip (enum n c m) ds = true)
    {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c m Z z K L) (y : ℕ → ℝ)
    (hy0 : ∀ j, 0 ≤ y j) (hy8 : ∀ j, y j ≤ 8)
    (hrows : ∀ d r, rowOf ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ d = some r → r.Holds y) :
    (goal ⟨n, c, m, Z, Dof n c Z, z, K, L⟩).ev y + (const ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ : ℝ) ≤ 0 := by
  obtain ⟨d, hd⟩ := checkZip_sound _ ds hchk _ (mem_enum V)
  exact dcheck_sound hd y hy0 (fun u hu j => by cases hu; exact_mod_cast hy8 j) hrows

end Shortcut.W8T.R8General
end
