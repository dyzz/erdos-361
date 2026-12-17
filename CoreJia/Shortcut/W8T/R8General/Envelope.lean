module
public import Shortcut.W8T.R8General.Cut
public import Shortcut.W8T.R8General.Three.Branch
public import Shortcut.W8T.R8General.Three.Uniform

@[expose] public section

-- Shortcut.W8T.R8General.Extend
section
/-! A newly forbidden sum must use the new class. Move one copy
to the last slot. Any further copies remain legal in the shorter sum. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c m i : ℕ} {Z G : List ℕ}

theorem lastSlot (n i : ℕ) (E : List ℕ) (t s : ℕ)
    (hs : s ∈ mulSet n (E ++ [i]) (t+1)) :
    s ∈ mulSet n E (t+1) ∨ ∃ a ∈ mulSet n (E ++ [i]) t, (a+i)%n = s := by
  induction t generalizing s with
  | zero =>
    rw [mem_mulSet] at hs ⊢
    obtain ⟨hl,a,ha,b,hb,rfl⟩ := hs
    rcases List.mem_append.mp hb with hb|hb
    · exact Or.inl ⟨hl,a,ha,b,hb,rfl⟩
    · cases List.mem_singleton.mp hb
      exact Or.inr ⟨a,ha,rfl⟩
  | succ t ih =>
    rw [mem_mulSet] at hs ⊢
    obtain ⟨hl,a,ha,b,hb,rfl⟩ := hs
    rcases List.mem_append.mp hb with hb|hb
    · rcases ih a ha with he|⟨u,hu,rfl⟩
      · exact Or.inl ⟨hl,a,he,b,hb,rfl⟩
      · right
        refine ⟨(u+b)%n,mem_mulSet.mpr ⟨Nat.mod_lt _ (by omega),u,hu,b,List.mem_append_left _ hb,rfl⟩,?_⟩
        rw [Nat.mod_add_mod,Nat.mod_add_mod,add_right_comm]
    · cases List.mem_singleton.mp hb
      exact Or.inr ⟨a,ha,rfl⟩


section
variable {Z : List ℕ}
/-- Enumerate additive multisets by the first available index. Repetitions
are allowed. Permutations of the summands give the same residue. -/
def nondecreasing (n : ℕ) (prev : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => []
  | i::R => ((prev (i::R)).map fun s => (s+i)%n) ++ nondecreasing n prev R

def combos (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => [0]
  | t+1, E => nondecreasing n (combos n t) E

theorem mem_combos (hn : 0 < n) (t : ℕ) (E : List ℕ) (s : ℕ) :
    s ∈ combos n t E ↔ s ∈ mulSet n E t := by
  induction t generalizing E s with
  | zero => rfl
  | succ t ih =>
    rw [combos]
    induction E with
    | nil => simp [nondecreasing, mem_mulSet]
    | cons i E he =>
      rw [nondecreasing,List.mem_append,he,List.mem_map]
      have eq : ∀ a, a ∈ i::E ↔ a ∈ E++[i] := by simp [or_comm]
      constructor
      · rintro (⟨x,hx,rfl⟩|h)
        · exact mem_mulSet.mpr ⟨Nat.mod_lt _ hn,x,(ih _ _).mp hx,i,List.mem_cons_self,rfl⟩
        · exact mulSet_mono (fun _ hz => List.mem_cons_of_mem i hz) _ _ h
      · intro h
        rw [mulSet_congr eq] at h
        rcases lastSlot n i E t s h with h|⟨x,hx,e⟩
        · exact .inr h
        · rw [← mulSet_congr eq] at hx
          exact .inl ⟨x,(ih _ _).mpr hx,e⟩

/-- Rotate a newly inserted summand into one of the two distinguished slots. -/
def firstSlot (n c m : ℕ) (Z : List ℕ) (i : ℕ) :=
  let S := combos n (m-2) (0::i::Z)
  !((i::Z).any fun z => S.any fun s => (i+z+s)%n == c)

theorem firstSlot_iff (hn : 0 < n) (hm : 3 ≤ m) (h : admiss n c m Z = true) :
    firstSlot n c m Z i = true ↔ admiss n c m (Z++[i]) = true := by
  have eq : ∀ x, x ∈ 0::i::Z ↔ x ∈ 0::Z++[i] := by simp [or_comm,or_assoc]
  simp only [firstSlot,admiss,hitZZ,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,
    beq_iff_eq,mem_combos hn] at h ⊢
  rw [mulSet_congr eq]
  constructor
  · rintro hh ⟨a,ha,b,hb,s,hs,e⟩
    have hz : b ∈ i::Z := by simpa [or_comm] using hb
    rcases List.mem_append.mp ha with ha|ha
    · rcases List.mem_append.mp hb with hb|hb
      · rw [show m-2=m-3+1 by omega] at hs
        rcases lastSlot n i (0::Z) (m-3) s hs with h0|⟨x,hx,rfl⟩
        · exact h ⟨a,ha,b,hb,s,by rwa [show m-2=m-3+1 by omega],e⟩
        · have hax : (x+a)%n ∈ mulSet n (0::Z++[i]) (m-2) := by
            rw [show m-2=m-3+1 by omega]
            exact mem_mulSet.mpr ⟨Nat.mod_lt _ hn,x,hx,a,List.mem_append_left _ (List.mem_cons_of_mem 0 ha),rfl⟩
          refine hh ⟨b,hz,_,hax,?_⟩
          rw [Nat.add_mod_mod] at e ⊢
          rwa [show i+b+(x+a)=a+b+(x+i) by omega]
      · have eb := List.mem_singleton.mp hb
        rw [eb,add_comm a i] at e
        exact hh ⟨a,List.mem_cons_of_mem _ ha,_,hs,e⟩
    · rw [List.mem_singleton.mp ha] at e
      exact hh ⟨b,hz,_,hs,e⟩
  · rintro hh ⟨b,hb,s,hs,e⟩
    exact hh ⟨i,by simp,b,by simpa [or_comm] using hb,s,hs,e⟩

def multiFront (n c m : ℕ) : List ℕ → List ℕ → List (List ℕ)
  | Z, [] => [Z]
  | Z, i::R => multiFront n c m Z R ++
      if firstSlot n c m Z i then multiFront n c m (Z++[i]) R else []

theorem multiFront_eq (hn : 0 < n) (hm : 3 ≤ m) (h : admiss n c m Z = true) (R : List ℕ) :
    multiFront n c m Z R = grow (admiss n c m) Z R := by
  induction R generalizing Z with
  | nil => simp [multiFront,grow,h]
  | cons i R ih =>
    rw [grow,ite_eq_left h,multiFront,ih h]
    by_cases hi : firstSlot n c m Z i = true
    · rw [ite_eq_left hi,ih ((firstSlot_iff hn hm h).mp hi)]
    · have hb := mt (firstSlot_iff (i:=i) hn hm h).mpr hi
      rw [ite_eq_right hi]
      cases R <;> conv_rhs => rhs; rw [grow,ite_eq_right hb]

theorem frontReduction (hn : 0 < n) (hm : 3 ≤ m) :
    fronts n c m = (multiFront n c m [] (List.range n)).filter (zOK n c) := by
  exact congrArg (List.filter (zOK n c)) (multiFront_eq (c:=c) (Z:=[]) hn hm (by rfl) (List.range n)).symm

def compact (n : ℕ) (E : List ℕ) (t : ℕ) :=
  if t ≤ 1 ∨ n = 0 then sums n E t else combos n t E

theorem compact_mem (n : ℕ) (E : List ℕ) (t s : ℕ) :
    s ∈ compact n E t ↔ s ∈ mulSet n E t := by
  unfold compact
  split
  · exact sums_mem _ _ _ _
  next h => exact mem_combos (by omega) _ _ _

theorem compact_hit (n c : ℕ) (Z E : List ℕ) (t : ℕ) :
    hitZZ n c Z (compact n E t) = hitZZ n c Z (sums n E t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hitZZ,List.any_eq_true,compact_mem,sums_mem]
end

def clear (n c m : ℕ) (Z G : List ℕ) := !hitZZ n c Z (sums n (0::G) (m-2))
def insertOK (n c m : ℕ) (Z G : List ℕ) (i : ℕ) :=
  !hitZZ n c Z ((compact n (0::G ++ [i]) (m-3)).map fun a => (a+i)%n)

theorem insertOK_iff (hn : 0 < n) (hm : 3 ≤ m) (hg : clear n c m Z G = true) :
    insertOK n c m Z G i = true ↔ clear n c m Z (G ++ [i]) = true := by
  have he : m-2=m-3+1 := by omega
  simp only [clear,insertOK,hit_sums,he,Bool.not_eq_true',← Bool.not_eq_true] at hg ⊢
  simp only [hitZZ,List.any_eq_true,List.mem_map,compact_mem] at hg ⊢
  constructor
  · rintro h ⟨a,ha,b,hb,s,hs,eq⟩
    rcases lastSlot n i (0::G) (m-3) s hs with ho|⟨v,hv,hve⟩
    · exact hg ⟨a,ha,b,hb,s,ho,eq⟩
    · exact h ⟨a,ha,b,hb,s,⟨v,hv,hve⟩,eq⟩
  · rintro h ⟨a,ha,b,hb,s,⟨v,hv,rfl⟩,eq⟩
    exact h ⟨a,ha,b,hb,_,mem_mulSet.mpr ⟨Nat.mod_lt _ hn,v,hv,i,by simp,rfl⟩,eq⟩

def extend (n c m : ℕ) (Z : List ℕ) : List ℕ → List ℕ → List (List ℕ)
  | G, [] => [G]
  | G, i::is => extend n c m Z G is ++
      if insertOK n c m Z G i then extend n c m Z (G ++ [i]) is else []

def fast (n c m : ℕ) (Z G rest : List ℕ) :=
  if clear n c m Z G then extend n c m Z G rest else []

theorem fast_eq (hn : 0 < n) (hm : 3 ≤ m) (Z G rest : List ℕ) :
    fast n c m Z G rest = grow (clear n c m Z) G rest := by
  unfold fast
  induction rest generalizing G with
  | nil => simp [grow,extend]
  | cons i rest ih =>
    rw [grow]
    by_cases hg : clear n c m Z G = true
    · rw [ite_eq_left hg,← ih,← ih]
      simp only [hg,ite_true,extend,insertOK_iff hn hm hg]
    · simp [hg]
end Shortcut.W8T.R8General.LB
end

-- Shortcut.W8T.R8General.Envelope
section
/-! Affine envelopes shared across K, L and the distinguished element.
The two cardinal inequalities compare costs at x=0 and x=1/2. -/
set_option autoImplicit false
set_option maxHeartbeats 0
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General Three Finset
variable {n c m z : ℕ} {Z K L : List ℕ} {y : ℕ → ℝ}

structure Envelope where
  G : List ℕ
  H : List ℕ
  r : ℕ
  t : ℕ
  d : DCert Rw

abbrev profile (n c m : ℕ) (Z : List ℕ) (z : ℕ) (K L : List ℕ) : Cfg :=
  ⟨n,c,m,Z,Dof n c Z,z,K,L⟩

def fitsSize (L K : List ℕ) (a : Envelope) : Bool :=
  let r := L.length - a.G.length
  let t := K.length - a.H.length
  decide (a.G ⊆ L ∧ a.H ⊆ K ∧ 2*r+t ≤ 2*a.r+a.t ∧ 10*r+3*t ≤ 10*a.r+3*a.t)

def checkLine (n c m : ℕ) (Z : List ℕ) (a : Envelope) :=
  let C := profile n c m Z 0 a.H a.G
  decide (a.G.Nodup ∧ a.H.Nodup ∧ a.H ⊆ a.G) &&
  a.d.terms.all (fun p => neutral p.1) &&
  dcheck (rowOf C) (merge (goal C) [(1,-(4*(a.r : ℤ)+6*a.t))])
    (const C + 12*(a.r : ℤ)+6*a.t) (some 8) a.d

theorem rowsProfile {H G : List ℕ} (gl : G ⊆ L) (hk : H ⊆ K)
    (hr : Rows (profile n c m Z z K L) y) : Rows (profile n c m Z z H G) y := by
  intro d r hd
  apply hr d
  cases d with
  | wle i =>
    simp only [rowOf] at hd ⊢
    split at hd
    · rename_i h
      rw [ite_eq_left ⟨h.1,h.2.1,gl h.2.2⟩]; exact hd
    · contradiction
  | vshift a i =>
    have hsub : (profile n c m Z z H G).shiftSet a ⊆ (profile n c m Z z K L).shiftSet a := by
      intro j hj
      simp only [Cfg.shiftSet,profile,List.mem_flatMap,List.mem_map] at hj ⊢
      obtain ⟨k,hk',l,hl,e⟩ := hj
      exact ⟨k,by by_cases h : m = 3 <;> simp only [h,ite_true,ite_false] at hk' ⊢; exact hk hk'; exact hk',l,gl hl,e⟩
    simp only [rowOf] at hd ⊢
    split at hd
    · rename_i h
      rw [ite_eq_left ⟨h.1,hsub h.2⟩]; exact hd
    · contradiction
  | _ => exact hd

theorem strip {A G : List ℕ} (ha : A.Nodup) (hg : G.Nodup) (hs : G ⊆ A)
    (f : ℕ → ℝ) (b : ℝ) (h : ∀ i ∈ A, f i ≤ b) :
    ∑ i ∈ A.toFinset, f i ≤ ∑ i ∈ G.toFinset, f i + ((A.length-G.length : ℕ):ℝ)*b := by
  have hsub : G.toFinset ⊆ A.toFinset := fun _ hi => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hi))
  have u := Finset.sum_le_card_nsmul (A.toFinset \ G.toFinset) f b
    (fun i hi => h i (List.mem_toFinset.mp (mem_sdiff.mp hi).1))
  rw [nsmul_eq_mul,card_sdiff_of_subset hsub,List.toFinset_card_of_nodup ha,List.toFinset_card_of_nodup hg] at u
  linarith only [u,Finset.sum_sdiff (f:=f) hsub]

theorem endpoints {r t R T : ℕ} {x : ℝ} (hx : 0 ≤ x) (hh : 2*x ≤ 1)
    (lo : 2*r+t ≤ 2*R+T) (hi : 10*r+3*t ≤ 10*R+3*T) :
    (r:ℝ)*(12-4*x)+t*(6-6*x) ≤ 12*R+6*T-(4*R+6*T)*x := by
  have h0 : 2*(r:ℝ)+t ≤ 2*R+T := by exact_mod_cast lo
  have h1 : 10*(r:ℝ)+3*t ≤ 10*R+3*T := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hh),mul_le_mul_of_nonneg_right h1 hx]

theorem lineSound {a : Envelope} (hv : checkLine n c m Z a = true) (hf : fitsSize L K a = true)
    (S : Setting (profile n c m Z z K L)) (hy0 : ∀ i, 0 ≤ y i) (hy8 : ∀ i, y i ≤ 8)
    (hr : Rows (profile n c m Z z K L) y) :
    (goal (profile n c m Z z K L)).ev y + (const (profile n c m Z z K L) : ℝ) ≤ 0 := by
  simp only [checkLine,Bool.and_eq_true,decide_eq_true_eq] at hv
  simp only [fitsSize,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨hG,hH,hHG⟩,hu⟩,hd⟩ := hv
  obtain ⟨gl,hk,h0,h1⟩ := hf
  let C := profile n c m Z z a.H a.G
  have sc : Setting C := ⟨S.npos,S.cn,S.m3,S.Znd,hH,hG,S.Zn,
    fun i hi => S.Ln _ (gl hi),fun _ hi => hHG hi,S.zZ,S.zz⟩
  have hd' : dcheck (rowOf C) (merge (goal C) [(1,-(4*(a.r : ℤ)+6*a.t))])
      (const C+12*(a.r : ℤ)+6*a.t) (some 8) a.d = true := by
    unfold dcheck at hd ⊢
    have he := fun b => neutralRun C 0 b a.d.terms hu
    change ∀ b, run (rowOf (profile n c m Z 0 a.H a.G)) b a.d.terms = run (rowOf C) b a.d.terms at he
    rw [he] at hd
    exact hd
  have hh := dcheck_sound hd' y hy0 (fun u h j => by cases h;exact_mod_cast hy8 j) (rowsProfile gl hk hr)
  rw [ev_merge,Form.ev_cons,show Form.ev [] y = 0 from rfl] at hh
  push_cast at hh
  have hw := weights S hr (hy0 1)
  have hl := strip (A:=L) S.Lnd hG gl (baseGain y) (12 - 4*y 1)
    (fun i hi => by unfold baseGain;linarith only [(hw i hi).1])
  have ht := strip (A:=K) S.Knd hH hk (gain y) (6 - 6*y 1)
    (fun i hi => by unfold gain;linarith only [(hw i (S.KL _ hi)).1])
  have hp := endpoints (hy0 1) (row_x hr) h0 h1
  have hc := score sc y
  rw [score S]
  dsimp only [C,profile,Cfg.v] at hh hc ⊢
  linarith only [hh,hc,hp,hl,ht]

def pairKL (n c m : ℕ) (Z A : List ℕ) :=
  let L := canon n A
  (kPrime n c Z L (sums n (0::L) (m-3)), L)

def assignLines (n c m : ℕ) (Z : List ℕ) (ds : List Envelope) : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | A::xs,i::ids => (match ds[i]? with
    | none => false
    | some a =>
      let p := pairKL n c m Z A
      fitsSize p.2 p.1 a) && assignLines n c m Z ds xs ids
  | _,_ => false

theorem assignSound {ds : List Envelope} (hv : ∀ a ∈ ds, checkLine n c m Z a = true) :
    ∀ xs ids, assignLines n c m Z ds xs ids = true →
    ∀ A ∈ xs, ∃ a, checkLine n c m Z a = true ∧
      fitsSize (pairKL n c m Z A).2 (pairKL n c m Z A).1 a = true
  | [],_,_,_,h => by contradiction
  | _::_,[],h,_,_ => by simp [assignLines] at h
  | A::xs,i::ids,h,B,hB => by
    rw [assignLines,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hB with rfl | hB
    · obtain ⟨ha,_⟩ := h
      split at ha
      · contradiction
      · rename_i a e
        exact ⟨a,hv _ (List.mem_of_getElem? e),ha⟩
    · exact assignSound hv xs ids h.2 B hB

def sealedCheck (n c m : ℕ) (Z G R : List ℕ) (ds : List Envelope) (ids : List ℕ) :=
  decide (0 < n ∧ 3 ≤ m) && ds.all (checkLine n c m Z) &&
    assignLines n c m Z ds (fast n c m Z G R) ids

theorem sealBranch {ds : List Envelope} {ids G R : List ℕ} (h : sealedCheck n c m Z G R ds ids = true) :
    Settled (branch n c m Z G R) := by
  simp only [sealedCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hn,hm⟩,hv⟩,ha⟩ := h
  rw [fast_eq hn hm] at ha
  intro C hc S y h0 h8 hr
  obtain ⟨A,hA,hC⟩ := List.mem_flatMap.mp hc
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hC
  obtain ⟨a,hd,hf⟩ := assignSound hv _ _ ha A hA
  exact lineSound hd hf S h0 h8 hr

theorem sealFiber {ds : List Envelope} {ids : List ℕ}
    (h : sealedCheck n c m Z Z ((Dof n c Z).filter fun i => !Z.contains i) ds ids = true) :
    Settled (fiber n c m Z) := sealBranch h

end Shortcut.W8T.R8General.LB
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General
variable {n c m i j : ℕ} {Z G A : List ℕ}

/-- Two separately admissible insertions can only conflict through a sum
involving both. For m = 4 this is one modular equality per pair in Z. -/
def jointOK (n c m : ℕ) (Z G : List ℕ) (i j : ℕ) : Bool :=
  if m = 4 then !Z.any (fun a => Z.any fun b => (a+b+i+j)%n == c)
  else !hitZZ n c Z ((sums n (0::G ++ [i,j]) (m-4)).map fun a => (a+i+j)%n)

theorem joint_iff (hn : 0 < n) (hm : 4 ≤ m) (hj : insertOK n c m Z G j = true) :
    jointOK n c m Z G i j = true ↔ insertOK n c m Z (G++[i]) j = true := by
  have jt : jointOK n c m Z G i j = true ↔
      ¬ ∃ a ∈ Z, ∃ b ∈ Z, ∃ s ∈ mulSet n (0::G ++ [i,j]) (m-4),
          (a+b+(s+i+j)%n)%n = c := by
    unfold jointOK
    split
    next e =>
      subst m
      simp [mulSet,Nat.add_mod_mod]
      simp [add_assoc]
    · simp [hitZZ,sums_mem]
  have hswap : ∀ z, z ∈ 0::(G++[i])++[j] ↔ z ∈ 0::G++[j]++[i] := by
    simp only [List.mem_cons,List.mem_append];tauto
  have hswap' : ∀ z, z ∈ 0::G++[i,j] ↔ z ∈ 0::G++[j]++[i] := by
    simp only [List.mem_cons,List.mem_append];tauto
  rw [jt]
  simp only [insertOK,hitZZ,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,List.mem_map,compact_mem,beq_iff_eq] at hj ⊢
  rw [show m-3=m-4+1 by omega, mulSet_congr hswap, mulSet_congr hswap']
  constructor
  · rintro h ⟨a,ha,b,hb,_,⟨s,hs,rfl⟩,eq⟩
    rcases lastSlot n i (0::G++[j]) (m-4) s hs with ho|⟨v,hv,rfl⟩
    · exact hj ⟨a,ha,b,hb,_,⟨s,by rwa [show m-3=m-4+1 by omega],rfl⟩,eq⟩
    · rw [Nat.mod_add_mod] at eq
      exact h ⟨a,ha,b,hb,v,hv,eq⟩
  · rintro h ⟨a,ha,b,hb,s,hs,eq⟩
    have he : ((s+i)%n+j)%n = (s+i+j)%n := Nat.mod_add_mod _ _ _
    exact h ⟨a,ha,b,hb,_,⟨(s+i)%n,mem_mulSet.mpr ⟨Nat.mod_lt _ hn,s,hs,i,by simp,rfl⟩,he⟩,eq⟩

theorem insert_anti (sub : G ⊆ A) (h : insertOK n c m Z A i = true) :
    insertOK n c m Z G i = true := by
  simp only [insertOK,hitZZ,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,List.mem_map,compact_mem] at h ⊢
  rintro ⟨a,ha,b,hb,_,⟨s,hs,rfl⟩,e⟩
  have sb : ∀ z ∈ 0::G++[i], z ∈ 0::A++[i] := by
    simp only [List.mem_cons,List.mem_append]
    intro z; specialize sub (a:=z)
    tauto
  exact h ⟨a,ha,b,hb,_,⟨s,mulSet_mono sb _ _ hs,rfl⟩,e⟩

theorem extend_filter (R : List ℕ) (sub : G ⊆ A) :
    extend n c m Z A (R.filter (insertOK n c m Z G)) = extend n c m Z A R := by
  induction R generalizing A with
  | nil => rfl
  | cons i R ih =>
    have sb : G ⊆ A++[i] := fun {_} h => List.mem_append_left _ (sub h)
    by_cases h : insertOK n c m Z G i = true
    · simp only [List.filter_cons,h,ite_true,extend,ih sub,ih sb]
    · have hn : ¬ insertOK n c m Z A i = true := fun e => h (insert_anti sub e)
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,extend,ih sub,hn,List.append_nil]

def compatible (n c m : ℕ) (Z : List ℕ) : ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, G, _ => [G]
  | _+1,G,[] => [G]
  | t+1,G,i::R => compatible n c m Z t G R ++
      compatible n c m Z t (G++[i]) (R.filter (jointOK n c m Z G i))

theorem compatible_eq (hn : 0 < n) (hm : 4 ≤ m) (t : ℕ) (R : List ℕ) (hl : R.length ≤ t)
    (h : ∀ i ∈ R, insertOK n c m Z G i = true) :
    compatible n c m Z t G R = extend n c m Z G R := by
  induction t generalizing G R with
  | zero => have : R = [] := by simpa using hl
            subst R; rfl
  | succ t ih =>
    cases R with
    | nil => rfl
    | cons i R =>
      have hi := h i List.mem_cons_self
      have hr : ∀ j ∈ R, insertOK n c m Z G j = true := fun _ hj => h _ (List.mem_cons_of_mem _ hj)
      have hlen := Nat.le_of_succ_le_succ hl
      have eq : R.filter (jointOK n c m Z G i) = R.filter (insertOK n c m Z (G++[i])) := by
        apply List.filter_congr
        intro j hj
        exact Bool.eq_iff_iff.mpr (joint_iff hn hm (hr j hj))
      rw [compatible,extend,ite_eq_left hi,ih R hlen hr,eq,
        ih _ ((List.length_filter_le _ _).trans hlen) (fun _ hj => (List.mem_filter.mp hj).2),
        extend_filter _ (List.Subset.refl _)]

def pruned (n c m : ℕ) (Z G R : List ℕ) :=
  if !hitZZ n c Z (compact n (0::G) (m-2)) then
    compatible n c m Z R.length G (R.filter (insertOK n c m Z G))
  else []

theorem pruned_eq (hn : 0 < n) (hm : 4 ≤ m) (Z G R : List ℕ) :
    pruned n c m Z G R = grow (clear n c m Z) G R := by
  rw [← fast_eq hn (by omega)]
  unfold pruned fast clear
  rw [compact_hit,compatible_eq hn hm _ _ (List.length_filter_le _ _) (fun _ h => (List.mem_filter.mp h).2),
    extend_filter _ (List.Subset.refl _)]

end Shortcut.W8T.R8General.LB
end

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Shortcut.W8T.R8General.LB
open Shortcut.W8T.Z Shortcut.W8T.R8General Three
variable {n c m z : ℕ} {Z A L K G R : List ℕ}

/-- The core Z is protected by the cut defining the support. If a point of Z
failed the K test it would already give a forbidden sum with two points in Z. -/
theorem protectedK (hn : 0 < n) (hm : 3 ≤ m) (hcl : clear n c m Z A = true)
    (la : L ⊆ A) {i : ℕ} (iz : i ∈ Z) (il : i ∈ L) :
    i ∈ kPrime n c Z L (sums n (0::L) (m-3)) := by
  apply List.mem_filter.mpr
  refine ⟨il,?_⟩
  simp only [Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
  rintro ⟨y,hy,j,hj,s,hs,he⟩
  have hs' := (sums_mem _ _ _ _).mp hs
  have hla : ∀ x ∈ 0::L, x ∈ 0::A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact List.mem_cons_of_mem _ (la h)
  have hu := mulSet_mono (n:=n) hla _ _ hs'
  have hb : (s+j)%n ∈ sums n (0::A) (m-2) := by
    rw [sums_mem,show m-2=m-3+1 by omega]
    exact mem_mulSet.mpr ⟨Nat.mod_lt _ hn,s,hu,j,List.mem_cons_of_mem _ (la hj),rfl⟩
  simp only [clear,Bool.not_eq_true',← Bool.not_eq_true,hitZZ,List.any_eq_true,beq_iff_eq] at hcl
  apply hcl
  refine ⟨y,hy,i,iz,_,hb,?_⟩
  rw [Nat.add_mod_mod,show y+i+(s+j)=y+j+s+i by omega]
  exact beq_iff_eq.mp he

/-- Each 20-bit record consists of a class k and witnesses y,j,s to its
exclusion from K. No completeness of this list is needed. -/
def outside (n c : ℕ) (Z A S : List ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | d+1,w =>
    let k := w % 32
    let y := (w / 32) % 32
    let j := (w / 1024) % 32
    let s := (w / 32768) % 32
    if A.contains k && Z.contains y && A.contains j && S.contains s && (y+j+s+k)%n == c
    then k :: outside n c Z A S d (w / 1048576) else []

theorem outside_sound {S : List ℕ} (d w : ℕ) :
    ∀ k ∈ outside n c Z A S d w, k ∈ A ∧ k ∉ kPrime n c Z A S := by
  induction d generalizing w with
  | zero => simp [outside]
  | succ d ih =>
    rw [outside]
    split
    next h =>
      simp only [Bool.and_eq_true,List.contains_iff_mem] at h
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · obtain ⟨⟨⟨⟨ha,hy⟩,hj⟩,hs⟩,he⟩ := h
        refine ⟨ha,?_⟩
        simp only [kPrime,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true]
        exact fun e => e.2 ⟨_,hy,_,hj,_,hs,he⟩
      · exact ih _ _ hk
    · simp

/-- In the branch L is the canonicalization of A. A few excluded
classes suffice to bound both endpoint costs of the entire support. -/
def cheapCap (n c m : ℕ) (Z A : List ℕ) (a : Envelope) (tag : ℕ) : Bool :=
  if tag = 0 then
    let p := pairKL n c m Z A
    fitsSize p.2 p.1 a
  else
    let D := outside n c Z A (sums n (0::A) (m-3)) ((tag-1)%16) ((tag-1)/16)
    let r := A.length - a.G.length
    let t := A.length - D.length - a.H.length
    decide (a.G ⊆ A ∧ a.H ⊆ Z ∧ D.Nodup ∧ 2*r+t ≤ 2*a.r+a.t ∧ 10*r+3*t ≤ 10*a.r+3*a.t)

theorem cheapCap_sound {a : Envelope} (hn : 0 < n) (hm : 3 ≤ m)
    (ha : A.all (· < n) = true) (hc : clear n c m Z A = true)
    (hg : a.H ⊆ a.G) (tag : ℕ) (ok : cheapCap n c m Z A a tag = true) :
    fitsSize (pairKL n c m Z A).2 (pairKL n c m Z A).1 a = true := by
  unfold cheapCap at ok
  split at ok
  · exact ok
  let L := canon n A
  let K := kPrime n c Z L (sums n (0::L) (m-3))
  let D := outside n c Z A (sums n (0::A) (m-3)) ((tag-1)%16) ((tag-1)/16)
  have mem : ∀ i, i ∈ L ↔ i ∈ A := by
    simp only [List.all_eq_true,decide_eq_true_eq] at ha
    intro i
    simp only [L,canon,List.mem_filter,List.mem_range,List.contains_iff_mem]
    exact ⟨And.right,fun h => ⟨ha _ h,h⟩⟩
  have la : L ⊆ A := fun {i} h => (mem i).mp h
  have bound : L.length ≤ A.length :=
    (List.nodup_range.filter _).length_le_of_subset la
  simp only [decide_eq_true_eq] at ok
  obtain ⟨ag,hz,nd,h0,h1⟩ := ok
  have gl : a.G ⊆ L := fun {i} hi => (mem i).mpr (ag hi)
  have hk : a.H ⊆ K := fun {_} hi => protectedK hn hm hc la (hz hi) (gl (hg hi))
  have lower : ∀ i ∈ D, i ∈ A ∧ i ∉ K := by
    intro i hi
    obtain ⟨ia,ik⟩ := outside_sound _ _ i hi
    refine ⟨ia,fun hit => ik ?_⟩
    have hE : ∀ j, j ∈ 0::L ↔ j ∈ 0::A := by simp [mem]
    have ht : ∀ j, j ∈ sums n (0::L) (m-3) ↔ j ∈ sums n (0::A) (m-3) := by
      intro j
      rw [sums_mem,sums_mem,mulSet_congr hE]
    simp only [K,kPrime,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,mem,ht] at hit ⊢
    exact hit
  have kn : K.Nodup := (List.nodup_range.filter _).filter _
  have dis : List.Disjoint D K := fun {_} hi => (lower _ hi).2
  have nd' : (D++K).Nodup := List.nodup_append.mpr ⟨nd,kn,fun _ ha _ hb e => dis ha (e.symm ▸ hb)⟩
  have sub : D++K ⊆ A := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact (lower i h).1
    · exact la (List.mem_of_mem_filter h)
  have len := nd'.length_le_of_subset sub
  rw [List.length_append] at len
  change fitsSize L K a = true
  simp only [fitsSize,decide_eq_true_eq]
  refine ⟨gl,hk,?_⟩
  change 2*(A.length - a.G.length)+(A.length - D.length - a.H.length) ≤ _ at h0
  change 10*(A.length - a.G.length)+3*(A.length - D.length - a.H.length) ≤ _ at h1
  omega

def assignCaps (n c m : ℕ) (Z : List ℕ) (ds : List Envelope) : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | A::xs,q::qs => (match ds[q%1024]? with
    | none => false
    | some a => A.all (· < n) && cheapCap n c m Z A a (q/1024)) &&
      assignCaps n c m Z ds xs qs
  | _,_ => false

theorem assignCaps_sound {ds : List Envelope} (hn : 0 < n) (hm : 3 ≤ m)
    (hv : ∀ a ∈ ds, checkLine n c m Z a = true) :
    ∀ xs ids, assignCaps n c m Z ds xs ids = true →
    ∀ A ∈ xs, clear n c m Z A = true →
      ∃ a, checkLine n c m Z a = true ∧
        fitsSize (pairKL n c m Z A).2 (pairKL n c m Z A).1 a = true
  | [],_,_,_,h,_ => by contradiction
  | _::_,[],h,_,_,_ => by contradiction
  | A::xs,q::qs,h,T,hT,hc => by
    rw [assignCaps,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hT with rfl|hT
    · obtain ⟨ha,_⟩ := h
      split at ha
      · contradiction
      · rename_i a e
        have hw := hv a (List.mem_of_getElem? e)
        refine ⟨a,hw,?_⟩
        simp only [checkLine,Bool.and_eq_true,decide_eq_true_eq] at hw
        rw [Bool.and_eq_true] at ha
        exact cheapCap_sound hn hm ha.1 hc hw.1.1.2.2 _ ha.2
    · exact assignCaps_sound hn (by omega) hv xs qs h.2 T hT hc

theorem clear_grow (h : A ∈ grow (clear n c m Z) G R) : clear n c m Z A = true := by
  induction R generalizing G with
  | nil =>
    rw [grow] at h
    split at h
    next hg => rwa [List.mem_singleton.mp h]
    · contradiction
  | cons i R ih =>
    rw [grow] at h
    split at h
    · rcases List.mem_append.mp h with h | h <;> exact ih h
    · contradiction

def capCheck (n c m : ℕ) (Z G R : List ℕ) (ds : List Envelope) (ids : List ℕ) :=
  decide (0 < n ∧ 4 ≤ m) && ds.all (checkLine n c m Z) &&
    assignCaps n c m Z ds (pruned n c m Z G R) ids

theorem capBranch {ds : List Envelope} {ids : List ℕ} (h : capCheck n c m Z G R ds ids = true) :
    Settled (branch n c m Z G R) := by
  simp only [capCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hn,hm⟩,hv⟩,ha⟩ := h
  rw [pruned_eq hn hm] at ha
  intro C hc S y h0 h8 hr
  obtain ⟨A,hA,hC⟩ := List.mem_flatMap.mp hc
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hC
  obtain ⟨a,hd,hf⟩ := assignCaps_sound hn (by omega) hv _ _ ha A hA (clear_grow hA)
  exact lineSound hd hf S h0 h8 hr

theorem capFiber {ds : List Envelope} {ids : List ℕ}
    (h : capCheck n c m Z Z ((Dof n c Z).filter fun i => !Z.contains i) ds ids = true) :
    Settled (fiber n c m Z) := capBranch h
end Shortcut.W8T.R8General.LB
end
