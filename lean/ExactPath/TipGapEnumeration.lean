import ExactPath.TipGapBase

namespace ExactPath.TipGap
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Prefix pruning tests only consequences of distinct vertex and edge ranks. -/
def coreSearchAtAB (a b : Fin 10) : List Core :=
  if a = b then [] else
  (List.finRange 10).flatMap fun c =>
  if ¬([a,b,c].Nodup ∧ [Nat.dist a.val b.val, Nat.dist b.val c.val].Nodup) then [] else
  (List.finRange 10).flatMap fun d =>
  if ¬([a,b,c,d].Nodup ∧ [Nat.dist a.val b.val, Nat.dist b.val c.val,
      Nat.dist b.val d.val].Nodup) then [] else
  (List.finRange 10).flatMap fun u =>
  if ¬([a,b,c,d,u].Nodup ∧ [Nat.dist a.val b.val, Nat.dist b.val c.val,
      Nat.dist b.val d.val, Nat.dist c.val u.val].Nodup) then [] else
  (List.finRange 10).flatMap fun r =>
  if CoreGraceful ![a,b,c,d,u,r] then [![a,b,c,d,u,r]] else []

def coreSearchAt (a : Fin 10) : List Core :=
  (List.finRange 10).flatMap (coreSearchAtAB a)

def coreSearch : List Core := (List.finRange 10).flatMap coreSearchAt

/-- No graceful order is dropped by prefix pruning. Leaf permutations need no
additional hypothesis; `graceful_core` proves the reduction for every labeling. -/
theorem coreSearch_complete (c : Core) (hc : CoreGraceful c) : c ∈ coreSearch := by
  have hn := hc.1
  have he := (List.nodup_append.mp hc.2).1
  rw [coreSearch, List.mem_flatMap]
  refine ⟨c 0, List.mem_finRange _, ?_⟩
  unfold coreSearchAt
  rw [List.mem_flatMap]
  refine ⟨c 1, List.mem_finRange _, ?_⟩
  unfold coreSearchAtAB
  have hab : c 0 ≠ c 1 := by
    simp only [coreVertices, List.ofFn_succ, List.nodup_cons, List.mem_cons, not_or] at hn
    exact hn.1.1
  rw [if_neg hab, List.mem_flatMap]
  refine ⟨c 2, List.mem_finRange _, ?_⟩
  have h3 : [c 0,c 1,c 2].Nodup ∧
      [Nat.dist (c 0).val (c 1).val, Nat.dist (c 1).val (c 2).val].Nodup := by
    simp_all [coreVertices, coreLengths, List.ofFn_succ, List.nodup_cons]
  rw [if_neg (not_not.mpr h3), List.mem_flatMap]
  refine ⟨c 3, List.mem_finRange _, ?_⟩
  have h4 : [c 0,c 1,c 2,c 3].Nodup ∧
      [Nat.dist (c 0).val (c 1).val, Nat.dist (c 1).val (c 2).val,
       Nat.dist (c 1).val (c 3).val].Nodup := by
    simp_all [coreVertices, coreLengths, List.ofFn_succ, List.nodup_cons]
  rw [if_neg (not_not.mpr h4), List.mem_flatMap]
  refine ⟨c 4, List.mem_finRange _, ?_⟩
  have h5 : [c 0,c 1,c 2,c 3,c 4].Nodup ∧
      [Nat.dist (c 0).val (c 1).val, Nat.dist (c 1).val (c 2).val,
       Nat.dist (c 1).val (c 3).val, Nat.dist (c 2).val (c 4).val].Nodup := by
    simp_all [coreVertices, coreLengths, List.ofFn_succ, List.nodup_cons]
  rw [if_neg (not_not.mpr h5), List.mem_flatMap]
  refine ⟨c 5, List.mem_finRange _, ?_⟩
  have hvec : c = ![c 0,c 1,c 2,c 3,c 4,c 5] := by
    funext i
    fin_cases i <;> rfl
  rw [← hvec, if_pos hc]
  simp

end ExactPath.TipGap
