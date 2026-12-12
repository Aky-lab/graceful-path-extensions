import ExactPath.OrderedSchedulingOperationalPreprocessing
import ExactPath.OrderedSchedulingDeadlinePreparation

/-! Primitive-traced numeric table preparation. Matrices are initial inputs;
all derived arrays are allocated and fully written by `tabulate`. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ}

def readLength (L : RatMatrix n) (u v : Fin n) : Run ℚ := do
  let row ← read L u
  read row v

def incomingLength (L : RatMatrix n) (P : Vector (Fin n) n) (r v : Fin n) : Run ℚ := do
  let root ← eqN v.val r.val
  choose root (fun _ => pure 0) (fun _ => do
    let p ← read P v
    let before ← leN p.val v.val
    choose before (fun _ => readLength L p v) (fun _ => readLength L v p))

 theorem incomingLength_cost (L : RatMatrix n) (P : Vector (Fin n) n) (r v : Fin n) :
    (incomingLength L P r v).cost ≤ 7 := by
  simp only [incomingLength,Run.cost_bind,eqN,emit_cost,choose_cost,Run.cost_pure,
    read,emit_value,leN,readLength]
  split_ifs <;> omega

 theorem incomingLength_value (L : RatMatrix n) (P : Vector (Fin n) n) (r v : Fin n) :
    (incomingLength L P r v).value =
      if v=r then 0 else if P[v] ≤ v then L[P[v]][v] else L[v][P[v]] := by
  simp [incomingLength,eqN,leN,readLength,read,Fin.ext_iff]

def lengths (vertices : List (Fin n)) (L : RatMatrix n) (P : Vector (Fin n) n) (r : Fin n) :=
  tabulate 0 (incomingLength L P r) vertices

 theorem lengths_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (L : RatMatrix n) (P : Vector (Fin n) n) (r : Fin n) :
    (lengths vertices L P r).cost ≤ 9*n+2 := by
  simpa [lengths,hl] using tabulate_cost 0 (incomingLength L P r) vertices 7
    (fun v _ => incomingLength_cost L P r v)

def strictSum (A : BoolMatrix n) (P : Vector ℚ n) (r v : Fin n) : List (Fin n) → Run ℚ
  | [] => emit .loop 0
  | w::ws => do
    let _ ← emit .loop ()
    let root ← eqN w.val r.val
    let nonroot ← notB root
    let self ← eqN w.val v.val
    let strict ← notB self
    let ancestor ← readAdj A w v
    let active ← andB nonroot strict
    let hit ← andB active ancestor
    let p ← read P w
    let term ← choose hit (fun _ => pure p) (fun _ => pure 0)
    let tail ← strictSum A P r v ws
    addQ term tail

 theorem strictSum_cost (A : BoolMatrix n) (P : Vector ℚ n) (r v : Fin n)
    (l : List (Fin n)) : (strictSum A P r v l).cost = 12*l.length+1 := by
  induction l with
  | nil => simp [strictSum]
  | cons w ws ih =>
    simp only [strictSum,Run.cost_bind,emit_cost,eqN,notB,readAdj_cost,andB,read,
      choose_cost,Run.cost_pure,ite_self,addQ,ih,List.length_cons]
    omega

 theorem strictSum_value (A : BoolMatrix n) (P : Vector ℚ n) (r v : Fin n)
    (l : List (Fin n)) : (strictSum A P r v l).value =
      (l.map (fun w => if w≠r ∧ w≠v ∧ A[w][v]=true then P[w] else 0)).sum := by
  induction l with
  | nil => simp [strictSum]
  | cons w ws ih =>
    simp [strictSum,eqN,notB,readAdj,read,andB,addQ,ih,Fin.ext_iff,and_assoc]

def deadline (vertices : List (Fin n)) (A : BoolMatrix n) (P : Vector ℚ n)
    (r : Fin n) (c : ℚ) (v : Fin n) : Run ℚ := do
  let a ← strictSum A P r v vertices
  let p ← read P v
  let cp ← mulQ c p
  addQ a cp

 theorem deadline_cost (vertices : List (Fin n)) (A : BoolMatrix n) (P : Vector ℚ n)
    (r : Fin n) (c : ℚ) (v : Fin n) :
    (deadline vertices A P r c v).cost = 12*vertices.length+4 := by
  simp [deadline,strictSum_cost,read,mulQ,addQ]

def deadlines (vertices : List (Fin n)) (A : BoolMatrix n) (P : Vector ℚ n)
    (r : Fin n) (eta : ℚ) : Run (Vector ℚ n) := do
  let d ← addQ 1 eta
  let q ← divQ 1 d
  let c ← addQ 1 q
  tabulate 0 (deadline vertices A P r c) vertices

 theorem deadlines_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (A : BoolMatrix n) (P : Vector ℚ n) (r : Fin n) (eta : ℚ) :
    (deadlines vertices A P r eta).cost ≤ 12*n^2+6*n+5 := by
  have h := tabulate_cost 0 (deadline vertices A P r (1+1/(1+eta))) vertices
    (12*n+4) (fun v _ => by rw [deadline_cost,hl])
  rw [hl] at h
  simp only [deadlines,Run.cost_bind,addQ,divQ,emit_cost,emit_value]
  nlinarith

 theorem deadlines_value (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (A : BoolMatrix n) (P : Vector ℚ n) (r : Fin n) (eta : ℚ) (v : Fin n) :
    (deadlines vertices A P r eta).value[v] =
      (vertices.map (fun w => if w≠r ∧ w≠v ∧ A[w][v]=true then P[w] else 0)).sum +
      (1+1/(1+eta))*P[v] := by
  simp only [deadlines,Run.value_bind,addQ,divQ,emit_value,
    tabulate_get _ _ _ v (complete v),deadline,strictSum_value,read,mulQ]

/-- The accumulator is always a deadline already read. Every candidate access,
comparison, branch and loop iteration is represented in the trace. -/
def minimumScan (row : Vector Bool n) (D : Vector ℚ n) : List (Fin n) → ℚ → Run ℚ
  | [], best => emit .loop best
  | w::ws, best => do
    let _ ← emit .loop ()
    let descendant ← read row w
    let d ← read D w
    let smaller ← leQ d best
    let candidate ← choose smaller (fun _ => pure d) (fun _ => pure best)
    let next ← choose descendant (fun _ => pure candidate) (fun _ => pure best)
    minimumScan row D ws next

 theorem minimumScan_cost (row : Vector Bool n) (D : Vector ℚ n)
    (l : List (Fin n)) (best : ℚ) : (minimumScan row D l best).cost = 6*l.length+1 := by
  induction l generalizing best with
  | nil => simp [minimumScan]
  | cons w ws ih =>
    simp only [minimumScan,Run.cost_bind,emit_cost,read,leQ,choose_cost,
      Run.cost_pure,ite_self,ih,List.length_cons]
    omega

 theorem minimumScan_value (row : Vector Bool n) (D : Vector ℚ n)
    (l : List (Fin n)) (best : ℚ) : (minimumScan row D l best).value =
      l.foldl (fun b w => if row[w] then min (D[w]) b else b) best := by
  induction l generalizing best with
  | nil => simp [minimumScan]
  | cons w ws ih => simp [minimumScan,read,leQ,ih,min_def]

def effectiveCell (vertices : List (Fin n)) (A : BoolMatrix n) (D : Vector ℚ n)
    (v : Fin n) : Run ℚ := do
  let row ← read A v
  let initial ← read D v
  minimumScan row D vertices initial

def effectives (vertices : List (Fin n)) (A : BoolMatrix n) (D : Vector ℚ n) :=
  tabulate 0 (effectiveCell vertices A D) vertices

 theorem effectives_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (A : BoolMatrix n) (D : Vector ℚ n) :
    (effectives vertices A D).cost ≤ 6*n^2+5*n+2 := by
  have h := tabulate_cost 0 (effectiveCell vertices A D) vertices (6*n+3)
    (fun v _ => by simp [effectiveCell,read,minimumScan_cost,hl]; omega)
  rw [hl] at h
  unfold effectives
  nlinarith

end ExactPath.OrderedPattern.Scheduling.Operational
