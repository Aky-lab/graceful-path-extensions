import ExactPath.OrderedSchedulingOperationalMachine
import ExactPath.OrderedSchedulingReachability

/-! # Traced adjacency queries and bounded breadth expansion -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
abbrev BoolMatrix (n : ℕ) := Vector (Vector Bool n) n
abbrev RatMatrix (n : ℕ) := Vector (Vector ℚ n) n

variable {n : ℕ}

def readAdj (M : BoolMatrix n) (u v : Fin n) : Run Bool := do
  let row ← read M u
  read row v

@[simp] theorem readAdj_value (M : BoolMatrix n) (u v : Fin n) :
    (readAdj M u v).value = M[u][v] := by simp [readAdj,read]
@[simp] theorem readAdj_cost (M : BoolMatrix n) (u v : Fin n) :
    (readAdj M u v).cost = 2 := by simp [readAdj,read]

/-- No opaque deleted-graph query: all endpoint tests and Boolean work emit
primitive instructions against the original adjacency input. -/
def deletedAdj (M : BoolMatrix n) (a b u v : Fin n) : Run Bool := do
  let base ← readAdj M u v
  let ua ← eqN u.val a.val
  let vb ← eqN v.val b.val
  let hit1 ← andB ua vb
  let ub ← eqN u.val b.val
  let va ← eqN v.val a.val
  let hit2 ← andB ub va
  let hit ← orB hit1 hit2
  let keep ← notB hit
  andB base keep

 theorem deletedAdj_cost (M : BoolMatrix n) (a b u v : Fin n) :
    (deletedAdj M a b u v).cost = 11 := by
  simp [deletedAdj,eqN,andB,orB,notB]

 theorem deletedAdj_value (M : BoolMatrix n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hM : ∀ u v, M[u][v] = decide (G.Adj u v))
    (a b u v : Fin n) :
    (deletedAdj M a b u v).value = decide ((G.deleteEdges {s(a,b)}).Adj u v) := by
  apply Bool.eq_iff_iff.mpr
  simp only [deletedAdj,Run.value_bind,readAdj_value,eqN,andB,orB,notB,emit_value]
  rw [hM u v]
  simp [SimpleGraph.deleteEdges_adj,Sym2.eq_iff,Fin.ext_iff]

/-- The caller supplies a traced adjacency implementation, not a free oracle. -/
def neighborScan (query : Fin n → Fin n → Run Bool) (old : Vector Bool n)
    (v : Fin n) : List (Fin n) → Run Bool
  | [] => emit .loop false
  | w::ws => do
    let _ ← emit .loop ()
    let reachable ← read old w
    let edge ← query v w
    let hit ← andB reachable edge
    let rest ← neighborScan query old v ws
    orB hit rest

 theorem neighborScan_cost (query : Fin n → Fin n → Run Bool) (Q : ℕ)
    (hQ : ∀ u v, (query u v).cost ≤ Q) (old : Vector Bool n) (v : Fin n)
    (l : List (Fin n)) :
    (neighborScan query old v l).cost ≤ (Q+4)*l.length+1 := by
  induction l with
  | nil => simp [neighborScan]
  | cons w ws ih =>
    have h := hQ v w
    simp only [neighborScan,Run.cost_bind,Run.value_bind,emit_cost,emit_value,read,andB,orB,List.length_cons]
    nlinarith

 theorem neighborScan_value (query : Fin n → Fin n → Run Bool) (old : Vector Bool n)
    (v : Fin n) (l : List (Fin n)) :
    (neighborScan query old v l).value = true ↔
      ∃ w ∈ l, old[w] = true ∧ (query v w).value = true := by
  induction l <;> simp_all [neighborScan,read,andB,orB,Bool.or_eq_true,List.exists_mem_cons]

def bfsRow (vertices : List (Fin n)) (query : Fin n → Fin n → Run Bool)
    (old : Vector Bool n) (v : Fin n) : Run Bool := do
  let prev ← read old v
  let next ← neighborScan query old v vertices
  orB prev next

 theorem bfsRow_cost (vertices : List (Fin n)) (query : Fin n → Fin n → Run Bool)
    (Q : ℕ) (hQ : ∀ u v, (query u v).cost ≤ Q) (old : Vector Bool n) (v : Fin n) :
    (bfsRow vertices query old v).cost ≤ (Q+4)*vertices.length+3 := by
  have h := neighborScan_cost query Q hQ old v vertices
  simp only [bfsRow,Run.cost_bind,Run.value_bind,read,orB,emit_cost,emit_value]
  omega

/-- Every round materializes its whole table before the next round reads it. -/
def bfsRounds (vertices : List (Fin n)) (query : Fin n → Fin n → Run Bool)
    (target : Fin n) : ℕ → Run (Vector Bool n)
  | 0 => do
    let _ ← emit .loop ()
    tabulate false (fun v => eqN v.val target.val) vertices
  | k+1 => do
    let _ ← emit .loop ()
    let old ← bfsRounds vertices query target k
    tabulate false (bfsRow vertices query old) vertices

 theorem bfsRounds_cost (vertices : List (Fin n)) (query : Fin n → Fin n → Run Bool)
    (Q : ℕ) (hQ : ∀ u v, (query u v).cost ≤ Q) (target : Fin n) (k : ℕ) :
    (bfsRounds vertices query target k).cost ≤
      3*vertices.length+3 + k*(vertices.length*((Q+4)*vertices.length+5)+3) := by
  induction k with
  | zero =>
    have h := tabulate_cost false (fun v : Fin n => eqN v.val target.val) vertices 1
      (fun _ _ => by simp [eqN])
    simp only [bfsRounds,Run.cost_bind,emit_cost,emit_value,Nat.zero_mul,Nat.add_zero]
    omega
  | succ k ih =>
    have h := tabulate_cost false (bfsRow vertices query (bfsRounds vertices query target k).value)
      vertices ((Q+4)*vertices.length+3) (fun v _ => bfsRow_cost vertices query Q hQ _ v)
    simp only [bfsRounds,Run.cost_bind,emit_cost,emit_value]
    nlinarith

 theorem bfsRounds_correct (vertices : List (Fin n)) (complete : ∀ v, v ∈ vertices)
    (query : Fin n → Fin n → Run Bool) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq : ∀ u v, (query u v).value = decide (G.Adj u v))
    (target : Fin n) (k : ℕ) (v : Fin n) :
    (bfsRounds vertices query target k).value[v] = true ↔ v ∈ reachSet G target k := by
  induction k generalizing v with
  | zero =>
    simp only [bfsRounds,Run.value_bind,emit_value,tabulate_get _ _ _ v (complete v),eqN]
    simp [reachSet,Fin.ext_iff]
  | succ k ih =>
    simp only [bfsRounds,Run.value_bind,emit_value,tabulate_get _ _ _ v (complete v),bfsRow,
      read,orB,Bool.or_eq_true,neighborScan_value]
    simp only [complete,true_and,hq,decide_eq_true_eq,ih]
    simp only [reachSet,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]

def bfs (vertices : List (Fin n)) (query : Fin n → Fin n → Run Bool)
    (source target : Fin n) : Run Bool := do
  let table ← bfsRounds vertices query target n
  read table source

 theorem bfs_correct (vertices : List (Fin n)) (complete : ∀ v, v ∈ vertices)
    (query : Fin n → Fin n → Run Bool) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hq : ∀ u v, (query u v).value = decide (G.Adj u v)) (u v : Fin n) :
    (bfs vertices query u v).value = reachableBool G u v := by
  apply Bool.eq_iff_iff.mpr
  simpa [bfs,read,reachableBool] using bfsRounds_correct vertices complete query G hq v n u

 theorem bfs_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (query : Fin n → Fin n → Run Bool) (Q : ℕ) (hQ : ∀ u v, (query u v).cost ≤ Q)
    (u v : Fin n) : (bfs vertices query u v).cost ≤ (Q+4)*n^3+5*n^2+6*n+4 := by
  have h := bfsRounds_cost vertices query Q hQ v n
  rw [hl] at h
  simp only [bfs,Run.cost_bind,Run.value_bind,read,emit_cost]
  calc
    _ ≤ (3*n+3+n*(n*((Q+4)*n+5)+3))+1 := by omega
    _ = _ := by ring

end ExactPath.OrderedPattern.Scheduling.Operational
