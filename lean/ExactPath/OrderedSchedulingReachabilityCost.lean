import ExactPath.OrderedSchedulingReachability

/-! A counted finite-vector breadth expansion. The unit operations counted here
are Boolean conjunction/disjunction/equality, adjacency queries, Boolean table
reads, and Boolean table writes. Loop and counter bookkeeping are not charged.
This is an abstract operation count, not a Lean, bit, or hardware runtime claim.
Each round materializes all rows and scans all vertices without early exit. -/
namespace ExactPath.OrderedPattern.Scheduling
namespace ReachabilityCost

/-- A result with an accumulated count of the specified unit operations. -/
abbrev Counted (α : Type) := α × ℕ

/-- Materialize the finite row computations, then extract their Boolean table.
Each stored Boolean costs one table write. The sum is instrumentation. -/
def tabulate {n : ℕ} (f : Fin n → Counted Bool) : Counted (Vector Bool n) :=
  let rows := Vector.ofFn f
  (rows.map Prod.fst, ∑ v : Fin n, ((rows[v]).2 + 1))

@[simp] theorem tabulate_get {n : ℕ} (f : Fin n → Counted Bool) (v : Fin n) :
    (tabulate f).1[v] = (f v).1 := by simp [tabulate]

@[simp] theorem tabulate_cost {n c : ℕ} (f : Fin n → Counted Bool)
    (h : ∀ v, (f v).2 = c) : (tabulate f).2 = n * (c + 1) := by
  simp [tabulate, h]

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Primitive operations of the abstract counted machine. -/
def readTable (old : Vector Bool n) (v : Fin n) : Counted Bool := (old[v], 1)
def queryAdj (v w : Fin n) : Counted Bool := (decide (G.Adj v w), 1)
def andBool (a b : Bool) : Counted Bool := (a && b, 1)
def orBool (a b : Bool) : Counted Bool := (a || b, 1)

/-- Each neighbor consumes one old-table read, one adjacency query, one AND,
and one OR, regardless of the values of the two inputs. -/
def scan (old : Vector Bool n) (v : Fin n) : List (Fin n) → Counted Bool
  | [] => (false, 0)
  | w :: ws =>
    let rest := scan old v ws
    let entry := readTable old w
    let edge := queryAdj G v w
    let hit := andBool entry.1 edge.1
    let result := orBool hit.1 rest.1
    (result.1, rest.2 + entry.2 + edge.2 + hit.2 + result.2)

theorem scan_cost (old : Vector Bool n) (v : Fin n) (ws : List (Fin n)) :
    (scan G old v ws).2 = 4 * ws.length := by
  induction ws with
  | nil => simp [scan]
  | cons w ws ih => simp [scan, ih, readTable, queryAdj, andBool, orBool]; omega

theorem scan_true (old : Vector Bool n) (v : Fin n) (ws : List (Fin n)) :
    (scan G old v ws).1 = true ↔ ∃ w ∈ ws, old[w] = true ∧ G.Adj v w := by
  induction ws with
  | nil => simp [scan]
  | cons w ws ih => simp [scan, ih, readTable, queryAdj, andBool, orBool, or_and_right, exists_or]

/-- A complete next row includes one old-table read and one OR. -/
def row (old : Vector Bool n) (v : Fin n) : Counted Bool :=
  let neighbors := scan G old v (List.finRange n)
  let entry := readTable old v
  let result := orBool entry.1 neighbors.1
  (result.1, neighbors.2 + entry.2 + result.2)

/-- Initial equality tests, followed by exactly the requested number of rounds. -/
def rounds (target : Fin n) : ℕ → Counted (Vector Bool n)
  | 0 => tabulate (fun v => (decide (v = target), 1))
  | k+1 =>
    let old := rounds target k
    let next := tabulate (row G old.1)
    (next.1, old.2 + next.2)

theorem rounds_correct (target : Fin n) (k : ℕ) (v : Fin n) :
    (rounds G target k).1[v] = true ↔ v ∈ reachSet G target k := by
  induction k generalizing v with
  | zero => simp [rounds, reachSet, tabulate]
  | succ k ih =>
    simp only [rounds, tabulate_get, row, readTable, orBool, Bool.or_eq_true, scan_true]
    simp only [List.mem_finRange, true_and]
    simp only [reachSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [ih]

/-- Exact operation count, including the initialization table. -/
theorem rounds_cost (target : Fin n) (k : ℕ) :
    (rounds G target k).2 = 2*n + k * (n * (4*n + 3)) := by
  induction k with
  | zero => simp [rounds, tabulate]; omega
  | succ k ih =>
    have hc : ∀ v : Fin n, (row G (rounds G target k).1 v).2 = 4*n+2 := by
      intro v; simp [row, scan_cost, readTable, orBool]
    simp only [rounds, ih, tabulate_cost _ hc]
    ring

/-- n breadth-expansion rounds and one final Boolean-table read. -/
def evaluate (source target : Fin n) : Counted Bool :=
  let table := rounds G target n
  let result := readTable table.1 source
  (result.1, table.2 + result.2)

theorem evaluate_eq_reachableBool (source target : Fin n) :
    (evaluate G source target).1 = reachableBool G source target := by
  apply Bool.eq_iff_iff.mpr
  simpa [evaluate, readTable, reachableBool] using rounds_correct G target n source

theorem evaluate_cost (source target : Fin n) :
    (evaluate G source target).2 = 4*n^3 + 3*n^2 + 2*n + 1 := by
  simp only [evaluate, readTable, rounds_cost]
  ring

theorem evaluate_cost_le (source target : Fin n) :
    (evaluate G source target).2 ≤ 4*n^3 + 3*n^2 + 2*n + 1 :=
  (evaluate_cost G source target).le

end ReachabilityCost
end ExactPath.OrderedPattern.Scheduling
