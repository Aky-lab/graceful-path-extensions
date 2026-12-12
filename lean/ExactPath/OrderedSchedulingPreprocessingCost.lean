import ExactPath.OrderedSchedulingParentCost
import ExactPath.OrderedSchedulingReachabilityCost

/-! # Counted actual adjacency preprocessing
The graph is indexed finite adjacency data. An unordered-pair comparison is a
unit operation in this model. A deleted-edge adjacency query requires at most
three units (original adjacency, pair mismatch, conjunction). Uniformly charging
three units for every BFS primitive is a conservative weighted interpretation.
-/
namespace ExactPath.OrderedPattern.Scheduling.PreprocessingCost
open Finset
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n)

def deletedReach (edge : Sym2 (Fin n)) (u v : Fin n) : Bool × ℕ :=
  let q := ReachabilityCost.evaluate (G.deleteEdges {edge}) u v
  (q.1,3*q.2)

 theorem deletedReach_value (edge : Sym2 (Fin n)) (u v : Fin n) :
    (deletedReach G edge u v).1 = reachableBool (G.deleteEdges {edge}) u v :=
  ReachabilityCost.evaluate_eq_reachableBool _ _ _

 theorem deletedReach_cost (edge : Sym2 (Fin n)) (u v : Fin n) :
    (deletedReach G edge u v).2 = 3*(4*n^3+3*n^2+2*n+1) := by
  simp only [deletedReach, ReachabilityCost.evaluate_cost]

def parentQuery (v w : Fin n) : Bool × ℕ := deletedReach G s(v,w) r w

def parents : Vector (Fin n) n × ℕ := ParentCost.table G r (parentQuery G r)

 theorem parents_value (hG : G.IsTree) (v : Fin n) :
    (parents G r).1[v] = parentExec G r hG v :=
  ParentCost.table_value G r _ hG (fun _ _ => deletedReach_value G _ _ _) v

 theorem parents_cost :
    (parents G r).2 ≤ n*((3*(4*n^3+3*n^2+2*n+1)+3)*n+2) :=
  ParentCost.table_cost G r _ _ (fun _ _ => (deletedReach_cost G _ _ _).le)

/-- Each ancestry cell uses the stored incoming parent and its edge-deletion
BFS. Root cells need just their equality test. -/
def ancestryCell (P : Vector (Fin n) n) (a v : Fin n) : Bool × ℕ :=
  if a=r then (true,1)
  else let q := deletedReach G s(P[a],a) r v
       (!q.1,q.2+3)

def ancestryRow (P : Vector (Fin n) n) (a : Fin n) : Vector Bool n × ℕ :=
  ReachabilityCost.tabulate (ancestryCell G r P a)

def ancestryTable (P : Vector (Fin n) n) : Vector (Vector Bool n) n × ℕ :=
  let rows := Vector.ofFn (ancestryRow G r P)
  (rows.map Prod.fst, (∑ a : Fin n, (rows[a].2+1)))

 theorem ancestryCell_value (hG : G.IsTree) (P : Vector (Fin n) n)
    (hP : ∀ a, P[a] = parentExec G r hG a) (a v : Fin n) :
    (ancestryCell G r P a v).1 = ancestryBool G r hG a v := by
  unfold ancestryCell ancestryBool
  split_ifs with h
  · rfl
  · simp only [deletedReach_value, hP]

 theorem ancestryTable_value (hG : G.IsTree) (P : Vector (Fin n) n)
    (hP : ∀ a, P[a] = parentExec G r hG a) (a v : Fin n) :
    (ancestryTable G r P).1[a][v] = ancestryBool G r hG a v := by
  simpa [ancestryTable, ancestryRow, ReachabilityCost.tabulate] using
    ancestryCell_value G r hG P hP a v

 theorem ancestryCell_cost (P : Vector (Fin n) n) (a v : Fin n) :
    (ancestryCell G r P a v).2 ≤ 3*(4*n^3+3*n^2+2*n+1)+3 := by
  unfold ancestryCell
  split_ifs
  · omega
  · simp only [deletedReach_cost]
    exact le_rfl

 theorem ancestryRow_cost (P : Vector (Fin n) n) (a : Fin n) :
    (ancestryRow G r P a).2 ≤ n*(3*(4*n^3+3*n^2+2*n+1)+4) := by
  have heq : (ancestryRow G r P a).2 = ∑ v : Fin n, ((ancestryCell G r P a v).2+1) := by
    simp [ancestryRow,ReachabilityCost.tabulate]
  rw [heq]
  calc
    _ ≤ ∑ _v : Fin n, (3*(4*n^3+3*n^2+2*n+1)+4) := by
      apply sum_le_sum
      intro v _
      have h := ancestryCell_cost G r P a v
      omega
    _ = _ := by simp

 theorem ancestryTable_cost (P : Vector (Fin n) n) :
    (ancestryTable G r P).2 ≤ n*(n*(3*(4*n^3+3*n^2+2*n+1)+4)+1) := by
  have heq : (ancestryTable G r P).2 = ∑ a : Fin n, ((ancestryRow G r P a).2+1) := by
    simp [ancestryTable]
  rw [heq]
  calc
    _ ≤ ∑ _a : Fin n, (n*(3*(4*n^3+3*n^2+2*n+1)+4)+1) := by
      apply sum_le_sum
      intro a _
      have h := ancestryRow_cost G r P a
      omega
    _ = _ := by simp

/-- Materialized parents and all ancestry entries for one actual root. -/
def prepare : (Vector (Fin n) n × Vector (Vector Bool n) n) × ℕ :=
  let P := parents G r
  let A := ancestryTable G r P.1
  ((P.1,A.1),P.2+A.2)

 theorem prepare_parent (hG : G.IsTree) (v : Fin n) :
    (prepare G r).1.1[v] = parentExec G r hG v := parents_value G r hG v

 theorem prepare_ancestry (hG : G.IsTree) (a v : Fin n) :
    (prepare G r).1.2[a][v] = ancestryBool G r hG a v :=
  ancestryTable_value G r hG _ (parents_value G r hG) a v

/-- Fifth-degree per-root preprocessing bound in the stated model. -/
theorem prepare_cost : (prepare G r).2 ≤ 24*n^5+18*n^4+12*n^3+13*n^2+3*n := by
  have hP := parents_cost G r
  have hA := ancestryTable_cost G r (parents G r).1
  change (parents G r).2 + (ancestryTable G r (parents G r).1).2 ≤ _
  calc
    _ ≤ n*((3*(4*n^3+3*n^2+2*n+1)+3)*n+2) +
        n*(n*(3*(4*n^3+3*n^2+2*n+1)+4)+1) := Nat.add_le_add hP hA
    _ = _ := by ring

end ExactPath.OrderedPattern.Scheduling.PreprocessingCost
