module
public import W0Lean.AllCorners
public import W0Lean.EnvelopeLower

@[expose] public section


/- Generated interval witnesses; every inclusion, disjointness and number is proved in Lean. -/
set_option maxHeartbeats 0
noncomputable section
open MeasureTheory Set
namespace Erdos361.W0Propagation
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.W0EnvelopeLower

theorem lower_piece_00 (d : ℝ) (hlo : (1 / 20 : ℝ) ≤ d) (hhi : d ≤ (11 / 210 : ℝ)) :
    (1 / 420 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 21 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 20 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 19 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 19 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_01 (d : ℝ) (hlo : (11 / 210 : ℝ) ≤ d) (hhi : d ≤ (1 / 19 : ℝ)) :
    d + (-1 / 20 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 20 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 18 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 18 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_02 (d : ℝ) (hlo : (1 / 19 : ℝ) ≤ d) (hhi : d ≤ (21 / 380 : ℝ)) :
    (1 / 380 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 20 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 19 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 18 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 18 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_03 (d : ℝ) (hlo : (21 / 380 : ℝ) ≤ d) (hhi : d ≤ (1 / 18 : ℝ)) :
    d + (-1 / 19 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 19 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 17 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 17 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_04 (d : ℝ) (hlo : (1 / 18 : ℝ) ≤ d) (hhi : d ≤ (10 / 171 : ℝ)) :
    (1 / 342 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 19 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 18 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 17 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 17 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_05 (d : ℝ) (hlo : (10 / 171 : ℝ) ≤ d) (hhi : d ≤ (1 / 17 : ℝ)) :
    d + (-1 / 18 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 18 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 16 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 16 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_06 (d : ℝ) (hlo : (1 / 17 : ℝ) ≤ d) (hhi : d ≤ (19 / 306 : ℝ)) :
    (1 / 306 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 18 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 17 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 16 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 16 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_07 (d : ℝ) (hlo : (19 / 306 : ℝ) ≤ d) (hhi : d ≤ (1 / 16 : ℝ)) :
    d + (-1 / 17 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 17 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 15 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 15 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_08 (d : ℝ) (hlo : (1 / 16 : ℝ) ≤ d) (hhi : d ≤ (9 / 136 : ℝ)) :
    (1 / 272 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 17 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 16 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 15 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 15 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_09 (d : ℝ) (hlo : (9 / 136 : ℝ) ≤ d) (hhi : d ≤ (1 / 15 : ℝ)) :
    d + (-1 / 16 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 16 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 14 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 14 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_10 (d : ℝ) (hlo : (1 / 15 : ℝ) ≤ d) (hhi : d ≤ (17 / 240 : ℝ)) :
    (1 / 240 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 16 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 15 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 14 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 14 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_11 (d : ℝ) (hlo : (17 / 240 : ℝ) ≤ d) (hhi : d ≤ (1 / 14 : ℝ)) :
    d + (-1 / 15 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 15 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 13 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 13 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_12 (d : ℝ) (hlo : (1 / 14 : ℝ) ≤ d) (hhi : d ≤ (8 / 105 : ℝ)) :
    (1 / 210 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 15 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 14 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 13 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 13 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_13 (d : ℝ) (hlo : (8 / 105 : ℝ) ≤ d) (hhi : d ≤ (1 / 13 : ℝ)) :
    d + (-1 / 14 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 14 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 12 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 12 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_14 (d : ℝ) (hlo : (1 / 13 : ℝ) ≤ d) (hhi : d ≤ (15 / 182 : ℝ)) :
    (1 / 182 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 14 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 13 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 12 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 12 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_15 (d : ℝ) (hlo : (15 / 182 : ℝ) ≤ d) (hhi : d ≤ (1 / 12 : ℝ)) :
    d + (-1 / 13 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 13 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 11 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 11 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_16 (d : ℝ) (hlo : (1 / 12 : ℝ) ≤ d) (hhi : d ≤ (7 / 78 : ℝ)) :
    (1 / 156 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 13 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 12 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 11 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 11 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_17 (d : ℝ) (hlo : (7 / 78 : ℝ) ≤ d) (hhi : d ≤ (1 / 11 : ℝ)) :
    d + (-1 / 12 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 12 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 10 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 10 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_18 (d : ℝ) (hlo : (1 / 11 : ℝ) ≤ d) (hhi : d ≤ (13 / 132 : ℝ)) :
    (1 / 132 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 12 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 11 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 10 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 10 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_19 (d : ℝ) (hlo : (13 / 132 : ℝ) ≤ d) (hhi : d ≤ (1 / 10 : ℝ)) :
    d + (-1 / 11 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 11 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 9 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 9 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_20 (d : ℝ) (hlo : (1 / 10 : ℝ) ≤ d) (hhi : d ≤ (6 / 55 : ℝ)) :
    (1 / 110 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 11 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 10 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 9 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 9 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_21 (d : ℝ) (hlo : (6 / 55 : ℝ) ≤ d) (hhi : d ≤ (1 / 9 : ℝ)) :
    d + (-1 / 10 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 10 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 8 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 8 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_22 (d : ℝ) (hlo : (1 / 9 : ℝ) ≤ d) (hhi : d ≤ (11 / 90 : ℝ)) :
    (1 / 90 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 10 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 9 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 8 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 8 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_23 (d : ℝ) (hlo : (11 / 90 : ℝ) ≤ d) (hhi : d ≤ (1 / 8 : ℝ)) :
    d + (-1 / 9 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 9 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 7 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 7 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_24 (d : ℝ) (hlo : (1 / 8 : ℝ) ≤ d) (hhi : d ≤ (5 / 36 : ℝ)) :
    (1 / 72 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 9 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 8 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 7 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 7 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_25 (d : ℝ) (hlo : (5 / 36 : ℝ) ≤ d) (hhi : d ≤ (1 / 7 : ℝ)) :
    d + (-1 / 8 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 8 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 6 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 6 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_26 (d : ℝ) (hlo : (1 / 7 : ℝ) ≤ d) (hhi : d ≤ (9 / 56 : ℝ)) :
    (1 / 56 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 8 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 7 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 6 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 6 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_27 (d : ℝ) (hlo : (9 / 56 : ℝ) ≤ d) (hhi : d ≤ (1 / 6 : ℝ)) :
    d + (-1 / 7 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 7 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 5 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 5 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_28 (d : ℝ) (hlo : (1 / 6 : ℝ) ≤ d) (hhi : d ≤ (4 / 21 : ℝ)) :
    (1 / 42 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 7 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 6 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 5 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 5 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_29 (d : ℝ) (hlo : (4 / 21 : ℝ) ≤ d) (hhi : d ≤ (1 / 5 : ℝ)) :
    d + (-1 / 6 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 6 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 4 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 4 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_30 (d : ℝ) (hlo : (1 / 5 : ℝ) ≤ d) (hhi : d ≤ (7 / 30 : ℝ)) :
    (1 / 30 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 6 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 5 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 4 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 4 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_31 (d : ℝ) (hlo : (7 / 30 : ℝ) ≤ d) (hhi : d ≤ (1 / 4 : ℝ)) :
    d + (-1 / 5 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 5 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 3 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 3 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_32 (d : ℝ) (hlo : (1 / 4 : ℝ) ≤ d) (hhi : d ≤ (79 / 280 : ℝ)) :
    (1 / 20 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 5 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 4 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 3 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 3 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_33 (d : ℝ) (hlo : (79 / 280 : ℝ) ≤ d) (hhi : d ≤ (2 / 7 : ℝ)) :
    d + (-13 / 56 : ℝ) ≤ envelope d := by
  let L : Fin 2 → ℝ := ![(1 / 8 : ℝ), (1 / 4 : ℝ)]
  let U : Fin 2 → ℝ := ![(1 / 7 : ℝ), d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 6 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 6 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_34 (d : ℝ) (hlo : (2 / 7 : ℝ) ≤ d) (hhi : d ≤ (921 / 3080 : ℝ)) :
    (3 / 56 : ℝ) ≤ envelope d := by
  let L : Fin 2 → ℝ := ![(1 / 8 : ℝ), (1 / 4 : ℝ)]
  let U : Fin 2 → ℝ := ![(1 / 7 : ℝ), (2 / 7 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 6 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 6 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_35 (d : ℝ) (hlo : (921 / 3080 : ℝ) ≤ d) (hhi : d ≤ (3 / 10 : ℝ)) :
    d + (-27 / 110 : ℝ) ≤ envelope d := by
  let L : Fin 3 → ℝ := ![(1 / 11 : ℝ), (2 / 11 : ℝ), (3 / 11 : ℝ)]
  let U : Fin 3 → ℝ := ![(1 / 10 : ℝ), (1 / 5 : ℝ), d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 9 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨2, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 9 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_36 (d : ℝ) (hlo : (3 / 10 : ℝ) ≤ d) (hhi : d ≤ (67 / 220 : ℝ)) :
    (3 / 55 : ℝ) ≤ envelope d := by
  let L : Fin 3 → ℝ := ![(1 / 11 : ℝ), (2 / 11 : ℝ), (3 / 11 : ℝ)]
  let U : Fin 3 → ℝ := ![(1 / 10 : ℝ), (1 / 5 : ℝ), (3 / 10 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 9 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨2, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 9 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_37 (d : ℝ) (hlo : (67 / 220 : ℝ) ≤ d) (hhi : d ≤ (1 / 3 : ℝ)) :
    d + (-1 / 4 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 4 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 2 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 2 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_38 (d : ℝ) (hlo : (1 / 3 : ℝ) ≤ d) (hhi : d ≤ (23 / 60 : ℝ)) :
    (1 / 12 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 4 : ℝ)]
  let U : Fin 1 → ℝ := ![(1 / 3 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 2 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 2 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_39 (d : ℝ) (hlo : (23 / 60 : ℝ) ≤ d) (hhi : d ≤ (2 / 5 : ℝ)) :
    d + (-3 / 10 : ℝ) ≤ envelope d := by
  let L : Fin 2 → ℝ := ![(1 / 6 : ℝ), (1 / 3 : ℝ)]
  let U : Fin 2 → ℝ := ![(1 / 5 : ℝ), d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 4 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 4 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_40 (d : ℝ) (hlo : (2 / 5 : ℝ) ≤ d) (hhi : d ≤ (59 / 140 : ℝ)) :
    (1 / 10 : ℝ) ≤ envelope d := by
  let L : Fin 2 → ℝ := ![(1 / 6 : ℝ), (1 / 3 : ℝ)]
  let U : Fin 2 → ℝ := ![(1 / 5 : ℝ), (2 / 5 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 4 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 4 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_41 (d : ℝ) (hlo : (59 / 140 : ℝ) ≤ d) (hhi : d ≤ (3 / 7 : ℝ)) :
    d + (-9 / 28 : ℝ) ≤ envelope d := by
  let L : Fin 3 → ℝ := ![(1 / 8 : ℝ), (1 / 4 : ℝ), (3 / 8 : ℝ)]
  let U : Fin 3 → ℝ := ![(1 / 7 : ℝ), (2 / 7 : ℝ), d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 6 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨2, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 6 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_42 (d : ℝ) (hlo : (3 / 7 : ℝ) ≤ d) (hhi : d ≤ (37 / 84 : ℝ)) :
    (3 / 28 : ℝ) ≤ envelope d := by
  let L : Fin 3 → ℝ := ![(1 / 8 : ℝ), (1 / 4 : ℝ), (3 / 8 : ℝ)]
  let U : Fin 3 → ℝ := ![(1 / 7 : ℝ), (2 / 7 : ℝ), (3 / 7 : ℝ)]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 6 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨2, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 6 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

theorem lower_piece_43 (d : ℝ) (hlo : (37 / 84 : ℝ) ≤ d) (hhi : d ≤ (1 / 2 : ℝ)) :
    d + (-1 / 3 : ℝ) ≤ envelope d := by
  let L : Fin 1 → ℝ := ![(1 / 3 : ℝ)]
  let U : Fin 1 → ℝ := ![d]
  have hL : ∀ i, 0 ≤ L i := by intro i; fin_cases i <;> norm_num [L]
  have hLU : ∀ i, L i ≤ U i := by intro i; fin_cases i <;> norm_num [L,U] <;> linarith
  have hU : ∀ i, U i ≤ d := by intro i; fin_cases i <;> norm_num [U] <;> linarith
  have hΓ : ∀ i, Set.Ioo (L i) (U i) ⊆ gamma 1 := by
    intro i
    fin_cases i
    · intro t ht
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change _ < t ∧ t < _
      norm_num [L,U,Set.mem_Ioo] at ht ⊢
      constructor <;> linarith [ht.1,ht.2]
  have hdis : Pairwise (fun i j => Disjoint (Set.Ioo (L i) (U i)) (Set.Ioo (L j) (U j))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try { exact False.elim (hij rfl) }
    all_goals
      apply Set.disjoint_left.mpr
      intro t ht hu
      norm_num [L,U,Set.mem_Ioo] at ht hu
      linarith [ht.1,ht.2,hu.1,hu.2]
  have h := intervals_le_envelope 1 (d := d) (by linarith) L U hL hLU hU hΓ hdis
  norm_num [L,U,Fin.sum_univ_succ] at h
  linarith

/- The following theorem is a reduction: the 22 mass bounds remain explicit hypotheses. -/
theorem propagate (f : ℝ → ℝ) (hm : Monotone f)
    (hl : ∀ x y : ℝ, x ≤ y → f y ≤ f x + (y-x))
    (hc0 : f (11 / 210 : ℝ) ≤ (1 / 420 : ℝ))
    (hc1 : f (21 / 380 : ℝ) ≤ (1 / 380 : ℝ))
    (hc2 : f (10 / 171 : ℝ) ≤ (1 / 342 : ℝ))
    (hc3 : f (19 / 306 : ℝ) ≤ (1 / 306 : ℝ))
    (hc4 : f (9 / 136 : ℝ) ≤ (1 / 272 : ℝ))
    (hc5 : f (17 / 240 : ℝ) ≤ (1 / 240 : ℝ))
    (hc6 : f (8 / 105 : ℝ) ≤ (1 / 210 : ℝ))
    (hc7 : f (15 / 182 : ℝ) ≤ (1 / 182 : ℝ))
    (hc8 : f (7 / 78 : ℝ) ≤ (1 / 156 : ℝ))
    (hc9 : f (13 / 132 : ℝ) ≤ (1 / 132 : ℝ))
    (hc10 : f (6 / 55 : ℝ) ≤ (1 / 110 : ℝ))
    (hc11 : f (11 / 90 : ℝ) ≤ (1 / 90 : ℝ))
    (hc12 : f (5 / 36 : ℝ) ≤ (1 / 72 : ℝ))
    (hc13 : f (9 / 56 : ℝ) ≤ (1 / 56 : ℝ))
    (hc14 : f (4 / 21 : ℝ) ≤ (1 / 42 : ℝ))
    (hc15 : f (7 / 30 : ℝ) ≤ (1 / 30 : ℝ))
    (hc16 : f (79 / 280 : ℝ) ≤ (1 / 20 : ℝ))
    (hc17 : f (921 / 3080 : ℝ) ≤ (3 / 56 : ℝ))
    (hc18 : f (67 / 220 : ℝ) ≤ (3 / 55 : ℝ))
    (hc19 : f (23 / 60 : ℝ) ≤ (1 / 12 : ℝ))
    (hc20 : f (59 / 140 : ℝ) ≤ (1 / 10 : ℝ))
    (hc21 : f (37 / 84 : ℝ) ≤ (3 / 28 : ℝ))
    (d : ℝ) (hdlo : (1 / 20 : ℝ) ≤ d) (hdhi : d ≤ (1 / 2 : ℝ)) :
    f d ≤ envelope d := by
  have hs0 (ha : (1 / 20 : ℝ) ≤ d) (hb : d ≤ (11 / 210 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_00 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc0]
  have hs1 (ha : (11 / 210 : ℝ) ≤ d) (hb : d ≤ (1 / 19 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_01 d ha hb
    have hf := hl (11 / 210 : ℝ) d ha
    linarith only [he, hf, hc0]
  have hs2 (ha : (1 / 19 : ℝ) ≤ d) (hb : d ≤ (21 / 380 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_02 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc1]
  have hs3 (ha : (21 / 380 : ℝ) ≤ d) (hb : d ≤ (1 / 18 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_03 d ha hb
    have hf := hl (21 / 380 : ℝ) d ha
    linarith only [he, hf, hc1]
  have hs4 (ha : (1 / 18 : ℝ) ≤ d) (hb : d ≤ (10 / 171 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_04 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc2]
  have hs5 (ha : (10 / 171 : ℝ) ≤ d) (hb : d ≤ (1 / 17 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_05 d ha hb
    have hf := hl (10 / 171 : ℝ) d ha
    linarith only [he, hf, hc2]
  have hs6 (ha : (1 / 17 : ℝ) ≤ d) (hb : d ≤ (19 / 306 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_06 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc3]
  have hs7 (ha : (19 / 306 : ℝ) ≤ d) (hb : d ≤ (1 / 16 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_07 d ha hb
    have hf := hl (19 / 306 : ℝ) d ha
    linarith only [he, hf, hc3]
  have hs8 (ha : (1 / 16 : ℝ) ≤ d) (hb : d ≤ (9 / 136 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_08 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc4]
  have hs9 (ha : (9 / 136 : ℝ) ≤ d) (hb : d ≤ (1 / 15 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_09 d ha hb
    have hf := hl (9 / 136 : ℝ) d ha
    linarith only [he, hf, hc4]
  have hs10 (ha : (1 / 15 : ℝ) ≤ d) (hb : d ≤ (17 / 240 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_10 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc5]
  have hs11 (ha : (17 / 240 : ℝ) ≤ d) (hb : d ≤ (1 / 14 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_11 d ha hb
    have hf := hl (17 / 240 : ℝ) d ha
    linarith only [he, hf, hc5]
  have hs12 (ha : (1 / 14 : ℝ) ≤ d) (hb : d ≤ (8 / 105 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_12 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc6]
  have hs13 (ha : (8 / 105 : ℝ) ≤ d) (hb : d ≤ (1 / 13 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_13 d ha hb
    have hf := hl (8 / 105 : ℝ) d ha
    linarith only [he, hf, hc6]
  have hs14 (ha : (1 / 13 : ℝ) ≤ d) (hb : d ≤ (15 / 182 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_14 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc7]
  have hs15 (ha : (15 / 182 : ℝ) ≤ d) (hb : d ≤ (1 / 12 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_15 d ha hb
    have hf := hl (15 / 182 : ℝ) d ha
    linarith only [he, hf, hc7]
  have hs16 (ha : (1 / 12 : ℝ) ≤ d) (hb : d ≤ (7 / 78 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_16 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc8]
  have hs17 (ha : (7 / 78 : ℝ) ≤ d) (hb : d ≤ (1 / 11 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_17 d ha hb
    have hf := hl (7 / 78 : ℝ) d ha
    linarith only [he, hf, hc8]
  have hs18 (ha : (1 / 11 : ℝ) ≤ d) (hb : d ≤ (13 / 132 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_18 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc9]
  have hs19 (ha : (13 / 132 : ℝ) ≤ d) (hb : d ≤ (1 / 10 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_19 d ha hb
    have hf := hl (13 / 132 : ℝ) d ha
    linarith only [he, hf, hc9]
  have hs20 (ha : (1 / 10 : ℝ) ≤ d) (hb : d ≤ (6 / 55 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_20 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc10]
  have hs21 (ha : (6 / 55 : ℝ) ≤ d) (hb : d ≤ (1 / 9 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_21 d ha hb
    have hf := hl (6 / 55 : ℝ) d ha
    linarith only [he, hf, hc10]
  have hs22 (ha : (1 / 9 : ℝ) ≤ d) (hb : d ≤ (11 / 90 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_22 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc11]
  have hs23 (ha : (11 / 90 : ℝ) ≤ d) (hb : d ≤ (1 / 8 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_23 d ha hb
    have hf := hl (11 / 90 : ℝ) d ha
    linarith only [he, hf, hc11]
  have hs24 (ha : (1 / 8 : ℝ) ≤ d) (hb : d ≤ (5 / 36 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_24 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc12]
  have hs25 (ha : (5 / 36 : ℝ) ≤ d) (hb : d ≤ (1 / 7 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_25 d ha hb
    have hf := hl (5 / 36 : ℝ) d ha
    linarith only [he, hf, hc12]
  have hs26 (ha : (1 / 7 : ℝ) ≤ d) (hb : d ≤ (9 / 56 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_26 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc13]
  have hs27 (ha : (9 / 56 : ℝ) ≤ d) (hb : d ≤ (1 / 6 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_27 d ha hb
    have hf := hl (9 / 56 : ℝ) d ha
    linarith only [he, hf, hc13]
  have hs28 (ha : (1 / 6 : ℝ) ≤ d) (hb : d ≤ (4 / 21 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_28 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc14]
  have hs29 (ha : (4 / 21 : ℝ) ≤ d) (hb : d ≤ (1 / 5 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_29 d ha hb
    have hf := hl (4 / 21 : ℝ) d ha
    linarith only [he, hf, hc14]
  have hs30 (ha : (1 / 5 : ℝ) ≤ d) (hb : d ≤ (7 / 30 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_30 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc15]
  have hs31 (ha : (7 / 30 : ℝ) ≤ d) (hb : d ≤ (1 / 4 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_31 d ha hb
    have hf := hl (7 / 30 : ℝ) d ha
    linarith only [he, hf, hc15]
  have hs32 (ha : (1 / 4 : ℝ) ≤ d) (hb : d ≤ (79 / 280 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_32 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc16]
  have hs33 (ha : (79 / 280 : ℝ) ≤ d) (hb : d ≤ (2 / 7 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_33 d ha hb
    have hf := hl (79 / 280 : ℝ) d ha
    linarith only [he, hf, hc16]
  have hs34 (ha : (2 / 7 : ℝ) ≤ d) (hb : d ≤ (921 / 3080 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_34 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc17]
  have hs35 (ha : (921 / 3080 : ℝ) ≤ d) (hb : d ≤ (3 / 10 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_35 d ha hb
    have hf := hl (921 / 3080 : ℝ) d ha
    linarith only [he, hf, hc17]
  have hs36 (ha : (3 / 10 : ℝ) ≤ d) (hb : d ≤ (67 / 220 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_36 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc18]
  have hs37 (ha : (67 / 220 : ℝ) ≤ d) (hb : d ≤ (1 / 3 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_37 d ha hb
    have hf := hl (67 / 220 : ℝ) d ha
    linarith only [he, hf, hc18]
  have hs38 (ha : (1 / 3 : ℝ) ≤ d) (hb : d ≤ (23 / 60 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_38 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc19]
  have hs39 (ha : (23 / 60 : ℝ) ≤ d) (hb : d ≤ (2 / 5 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_39 d ha hb
    have hf := hl (23 / 60 : ℝ) d ha
    linarith only [he, hf, hc19]
  have hs40 (ha : (2 / 5 : ℝ) ≤ d) (hb : d ≤ (59 / 140 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_40 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc20]
  have hs41 (ha : (59 / 140 : ℝ) ≤ d) (hb : d ≤ (3 / 7 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_41 d ha hb
    have hf := hl (59 / 140 : ℝ) d ha
    linarith only [he, hf, hc20]
  have hs42 (ha : (3 / 7 : ℝ) ≤ d) (hb : d ≤ (37 / 84 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_42 d ha hb
    have hf := hm hb
    linarith only [he, hf, hc21]
  have hs43 (ha : (37 / 84 : ℝ) ≤ d) (hb : d ≤ (1 / 2 : ℝ)) : f d ≤ envelope d := by
    have he := lower_piece_43 d ha hb
    have hf := hl (37 / 84 : ℝ) d ha
    linarith only [he, hf, hc21]
  by_cases hb0 : d ≤ (11 / 210 : ℝ)
  · exact hs0 (by first | with_reducible exact hdlo | linarith only [hdlo]) hb0
  by_cases hb1 : d ≤ (1 / 19 : ℝ)
  · exact hs1 (by first | with_reducible exact hb0 | linarith only [hb0]) hb1
  by_cases hb2 : d ≤ (21 / 380 : ℝ)
  · exact hs2 (by first | with_reducible exact hb1 | linarith only [hb1]) hb2
  by_cases hb3 : d ≤ (1 / 18 : ℝ)
  · exact hs3 (by first | with_reducible exact hb2 | linarith only [hb2]) hb3
  by_cases hb4 : d ≤ (10 / 171 : ℝ)
  · exact hs4 (by first | with_reducible exact hb3 | linarith only [hb3]) hb4
  by_cases hb5 : d ≤ (1 / 17 : ℝ)
  · exact hs5 (by first | with_reducible exact hb4 | linarith only [hb4]) hb5
  by_cases hb6 : d ≤ (19 / 306 : ℝ)
  · exact hs6 (by first | with_reducible exact hb5 | linarith only [hb5]) hb6
  by_cases hb7 : d ≤ (1 / 16 : ℝ)
  · exact hs7 (by first | with_reducible exact hb6 | linarith only [hb6]) hb7
  by_cases hb8 : d ≤ (9 / 136 : ℝ)
  · exact hs8 (by first | with_reducible exact hb7 | linarith only [hb7]) hb8
  by_cases hb9 : d ≤ (1 / 15 : ℝ)
  · exact hs9 (by first | with_reducible exact hb8 | linarith only [hb8]) hb9
  by_cases hb10 : d ≤ (17 / 240 : ℝ)
  · exact hs10 (by first | with_reducible exact hb9 | linarith only [hb9]) hb10
  by_cases hb11 : d ≤ (1 / 14 : ℝ)
  · exact hs11 (by first | with_reducible exact hb10 | linarith only [hb10]) hb11
  by_cases hb12 : d ≤ (8 / 105 : ℝ)
  · exact hs12 (by first | with_reducible exact hb11 | linarith only [hb11]) hb12
  by_cases hb13 : d ≤ (1 / 13 : ℝ)
  · exact hs13 (by first | with_reducible exact hb12 | linarith only [hb12]) hb13
  by_cases hb14 : d ≤ (15 / 182 : ℝ)
  · exact hs14 (by first | with_reducible exact hb13 | linarith only [hb13]) hb14
  by_cases hb15 : d ≤ (1 / 12 : ℝ)
  · exact hs15 (by first | with_reducible exact hb14 | linarith only [hb14]) hb15
  by_cases hb16 : d ≤ (7 / 78 : ℝ)
  · exact hs16 (by first | with_reducible exact hb15 | linarith only [hb15]) hb16
  by_cases hb17 : d ≤ (1 / 11 : ℝ)
  · exact hs17 (by first | with_reducible exact hb16 | linarith only [hb16]) hb17
  by_cases hb18 : d ≤ (13 / 132 : ℝ)
  · exact hs18 (by first | with_reducible exact hb17 | linarith only [hb17]) hb18
  by_cases hb19 : d ≤ (1 / 10 : ℝ)
  · exact hs19 (by first | with_reducible exact hb18 | linarith only [hb18]) hb19
  by_cases hb20 : d ≤ (6 / 55 : ℝ)
  · exact hs20 (by first | with_reducible exact hb19 | linarith only [hb19]) hb20
  by_cases hb21 : d ≤ (1 / 9 : ℝ)
  · exact hs21 (by first | with_reducible exact hb20 | linarith only [hb20]) hb21
  by_cases hb22 : d ≤ (11 / 90 : ℝ)
  · exact hs22 (by first | with_reducible exact hb21 | linarith only [hb21]) hb22
  by_cases hb23 : d ≤ (1 / 8 : ℝ)
  · exact hs23 (by first | with_reducible exact hb22 | linarith only [hb22]) hb23
  by_cases hb24 : d ≤ (5 / 36 : ℝ)
  · exact hs24 (by first | with_reducible exact hb23 | linarith only [hb23]) hb24
  by_cases hb25 : d ≤ (1 / 7 : ℝ)
  · exact hs25 (by first | with_reducible exact hb24 | linarith only [hb24]) hb25
  by_cases hb26 : d ≤ (9 / 56 : ℝ)
  · exact hs26 (by first | with_reducible exact hb25 | linarith only [hb25]) hb26
  by_cases hb27 : d ≤ (1 / 6 : ℝ)
  · exact hs27 (by first | with_reducible exact hb26 | linarith only [hb26]) hb27
  by_cases hb28 : d ≤ (4 / 21 : ℝ)
  · exact hs28 (by first | with_reducible exact hb27 | linarith only [hb27]) hb28
  by_cases hb29 : d ≤ (1 / 5 : ℝ)
  · exact hs29 (by first | with_reducible exact hb28 | linarith only [hb28]) hb29
  by_cases hb30 : d ≤ (7 / 30 : ℝ)
  · exact hs30 (by first | with_reducible exact hb29 | linarith only [hb29]) hb30
  by_cases hb31 : d ≤ (1 / 4 : ℝ)
  · exact hs31 (by first | with_reducible exact hb30 | linarith only [hb30]) hb31
  by_cases hb32 : d ≤ (79 / 280 : ℝ)
  · exact hs32 (by first | with_reducible exact hb31 | linarith only [hb31]) hb32
  by_cases hb33 : d ≤ (2 / 7 : ℝ)
  · exact hs33 (by first | with_reducible exact hb32 | linarith only [hb32]) hb33
  by_cases hb34 : d ≤ (921 / 3080 : ℝ)
  · exact hs34 (by first | with_reducible exact hb33 | linarith only [hb33]) hb34
  by_cases hb35 : d ≤ (3 / 10 : ℝ)
  · exact hs35 (by first | with_reducible exact hb34 | linarith only [hb34]) hb35
  by_cases hb36 : d ≤ (67 / 220 : ℝ)
  · exact hs36 (by first | with_reducible exact hb35 | linarith only [hb35]) hb36
  by_cases hb37 : d ≤ (1 / 3 : ℝ)
  · exact hs37 (by first | with_reducible exact hb36 | linarith only [hb36]) hb37
  by_cases hb38 : d ≤ (23 / 60 : ℝ)
  · exact hs38 (by first | with_reducible exact hb37 | linarith only [hb37]) hb38
  by_cases hb39 : d ≤ (2 / 5 : ℝ)
  · exact hs39 (by first | with_reducible exact hb38 | linarith only [hb38]) hb39
  by_cases hb40 : d ≤ (59 / 140 : ℝ)
  · exact hs40 (by first | with_reducible exact hb39 | linarith only [hb39]) hb40
  by_cases hb41 : d ≤ (3 / 7 : ℝ)
  · exact hs41 (by first | with_reducible exact hb40 | linarith only [hb40]) hb41
  by_cases hb42 : d ≤ (37 / 84 : ℝ)
  · exact hs42 (by first | with_reducible exact hb41 | linarith only [hb41]) hb42
  exact hs43 (by first | with_reducible exact hb42 | linarith only [hb42]) hdhi

theorem prefixMass_large_band {Q : Type*} [Fintype Q] [AddCommGroup Q] (Ω : Q → Set ℝ)
    (hc0 : prefixMass Ω (11 / 210 : ℝ) ≤ (1 / 420 : ℝ))
    (hc1 : prefixMass Ω (21 / 380 : ℝ) ≤ (1 / 380 : ℝ))
    (hc2 : prefixMass Ω (10 / 171 : ℝ) ≤ (1 / 342 : ℝ))
    (hc3 : prefixMass Ω (19 / 306 : ℝ) ≤ (1 / 306 : ℝ))
    (hc4 : prefixMass Ω (9 / 136 : ℝ) ≤ (1 / 272 : ℝ))
    (hc5 : prefixMass Ω (17 / 240 : ℝ) ≤ (1 / 240 : ℝ))
    (hc6 : prefixMass Ω (8 / 105 : ℝ) ≤ (1 / 210 : ℝ))
    (hc7 : prefixMass Ω (15 / 182 : ℝ) ≤ (1 / 182 : ℝ))
    (hc8 : prefixMass Ω (7 / 78 : ℝ) ≤ (1 / 156 : ℝ))
    (hc9 : prefixMass Ω (13 / 132 : ℝ) ≤ (1 / 132 : ℝ))
    (hc10 : prefixMass Ω (6 / 55 : ℝ) ≤ (1 / 110 : ℝ))
    (hc11 : prefixMass Ω (11 / 90 : ℝ) ≤ (1 / 90 : ℝ))
    (hc12 : prefixMass Ω (5 / 36 : ℝ) ≤ (1 / 72 : ℝ))
    (hc13 : prefixMass Ω (9 / 56 : ℝ) ≤ (1 / 56 : ℝ))
    (hc14 : prefixMass Ω (4 / 21 : ℝ) ≤ (1 / 42 : ℝ))
    (hc15 : prefixMass Ω (7 / 30 : ℝ) ≤ (1 / 30 : ℝ))
    (hc16 : prefixMass Ω (79 / 280 : ℝ) ≤ (1 / 20 : ℝ))
    (hc17 : prefixMass Ω (921 / 3080 : ℝ) ≤ (3 / 56 : ℝ))
    (hc18 : prefixMass Ω (67 / 220 : ℝ) ≤ (3 / 55 : ℝ))
    (hc19 : prefixMass Ω (23 / 60 : ℝ) ≤ (1 / 12 : ℝ))
    (hc20 : prefixMass Ω (59 / 140 : ℝ) ≤ (1 / 10 : ℝ))
    (hc21 : prefixMass Ω (37 / 84 : ℝ) ≤ (3 / 28 : ℝ))
    (d : ℝ) (hdlo : (1 / 20 : ℝ) ≤ d) (hdhi : d ≤ (1 / 2 : ℝ)) :
    prefixMass Ω d ≤ envelope d := by
  exact propagate (prefixMass Ω) (fun _ _ h => prefixMass_mono Ω h)
    (fun _ _ h => prefixMass_lipschitz Ω h) hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 d hdlo hdhi

end Erdos361.W0Propagation
