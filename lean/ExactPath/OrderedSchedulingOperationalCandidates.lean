import ExactPath.OrderedSchedulingOperationalBranches
import ExactPath.OrderedSchedulingOperationalMasks
import ExactPath.OrderedSchedulingOperationalNeighborRanks

/-! Charged root-branch index and side-table materialization. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ}

 theorem neighborIndex_rank (M : BoolMatrix n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : ∀ u v, M[u][v]=decide (G.Adj u v)) (r v : Fin n) :
    (neighborIndex M r v (List.finRange n)).value=neighborRank G r v := by
  rw [neighborIndex_value M G hM, ← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
  simp only [neighborRank,Finset.sum_boole]
  apply congrArg Finset.card
  ext w
  simp

def indexCell (vertices : List (Fin n)) (M : BoolMatrix n) (P : Vector (Fin n) n)
    (r : Fin n) (fuel : ℕ) (v : Fin n) : Run ℕ := do
  let root ← eqN v.val r.val
  choose root (fun _ => pure 0) (fun _ => do
    let branch ← branchWalk P r fuel v
    neighborIndex M r branch vertices)

 theorem indexCell_cost (vertices : List (Fin n)) (M : BoolMatrix n) (P : Vector (Fin n) n)
    (r : Fin n) (fuel : ℕ) (v : Fin n) :
    (indexCell vertices M P r fuel v).cost ≤ 4*fuel+7*vertices.length+4 := by
  have h := branchWalk_cost P r fuel v
  simp only [indexCell,Run.cost_bind,eqN,emit_cost,choose_cost,Run.cost_pure,neighborIndex_cost]
  split_ifs <;> omega

def branchIndices (vertices : List (Fin n)) (M : BoolMatrix n) (P : Vector (Fin n) n)
    (r : Fin n) (fuel : ℕ) := tabulate 0 (indexCell vertices M P r fuel) vertices

 theorem branchIndices_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (M : BoolMatrix n) (P : Vector (Fin n) n) (r : Fin n) :
    (branchIndices vertices M P r (n*n+n+1)).cost ≤ 4*n^3+11*n^2+10*n+2 := by
  have h := tabulate_cost 0 (indexCell vertices M P r (n*n+n+1)) vertices
    (4*(n*n+n+1)+7*n+4) (fun v _ => by simpa [hl] using indexCell_cost vertices M P r (n*n+n+1) v)
  rw [hl] at h
  unfold branchIndices
  nlinarith

/-- A dependent natural comparison preserves its proof for safe indexing.
The comparison and branch are each emitted once; no repeated hidden test. -/
def boundedBit (mask : Vector Bool 3) (i : ℕ) : Run Bool := do
  let decision ← emit .natLt (inferInstance : Decidable (i<3))
  let _ ← emit .branch ()
  match decision with
  | .isTrue h => read mask ⟨i,h⟩
  | .isFalse _ => pure false

 theorem boundedBit_value (mask : Vector Bool 3) (i : ℕ) :
    (boundedBit mask i).value = if h:i<3 then mask[i] else false := by
  simp only [boundedBit,Run.value_bind,emit_value]
  split <;> simp_all [read]

 theorem boundedBit_cost (mask : Vector Bool 3) (i : ℕ) : (boundedBit mask i).cost≤3 := by
  simp only [boundedBit,Run.cost_bind,emit_cost,emit_value]
  split <;> simp [read]

def sideCell (I : Vector ℕ n) (mask : Vector Bool 3) (v : Fin n) : Run Bool := do
  let i ← read I v
  boundedBit mask i

def sideArray (vertices : List (Fin n)) (I : Vector ℕ n) (mask : Vector Bool 3) :=
  tabulate false (sideCell I mask) vertices

 theorem sideArray_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (I : Vector ℕ n) (mask : Vector Bool 3) : (sideArray vertices I mask).cost≤6*n+2 := by
  have h := tabulate_cost false (sideCell I mask) vertices 4
    (fun v _ => by simpa [sideCell,read] using Nat.add_le_add_left (boundedBit_cost mask I[v]) 1)
  simpa [sideArray,hl] using h

 theorem sideArray_value (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (I : Vector ℕ n) (mask : Vector Bool 3) (v : Fin n) :
    (sideArray vertices I mask).value[v] = if h:I[v]<3 then mask[I[v]] else false := by
  rw [sideArray,tabulate_get _ _ _ v (complete v)]
  simp [sideCell,read,boundedBit_value]

end ExactPath.OrderedPattern.Scheduling.Operational
