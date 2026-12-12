import ExactPath.OrderedSchedulingOperationalBFS

/-! # Traced construction of actual parent and ancestry arrays -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ}

def incomingQuery (vertices : List (Fin n)) (M : BoolMatrix n)
    (r v w : Fin n) : Run Bool := do
  let adjacent ← readAdj M v w
  let connected ← bfs vertices (deletedAdj M v w) r w
  andB adjacent connected

 theorem incomingQuery_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (M : BoolMatrix n) (r v w : Fin n) :
    (incomingQuery vertices M r v w).cost ≤ 15*n^3+5*n^2+6*n+7 := by
  have h := bfs_cost vertices hl (deletedAdj M v w) 11
    (fun _ _ => (deletedAdj_cost M _ _ _ _).le) r w
  simp only [incomingQuery,Run.cost_bind,readAdj_cost,andB,emit_cost]
  omega

 theorem incomingQuery_value (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (M : BoolMatrix n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : ∀ u v, M[u][v] = decide (G.Adj u v)) (r v w : Fin n) :
    (incomingQuery vertices M r v w).value = decide (Incoming G r v w) := by
  simp only [incomingQuery,Run.value_bind,readAdj_value,andB,emit_value]
  rw [hM, bfs_correct vertices complete _ (G.deleteEdges {s(v,w)})
    (deletedAdj_value M G hM v w)]
  simp [Incoming]

def parentSearch (vertices : List (Fin n)) (M : BoolMatrix n) (r v : Fin n) :
    List (Fin n) → Run (Fin n)
  | [] => emit .loop r
  | w::ws => do
    let _ ← emit .loop ()
    let hit ← incomingQuery vertices M r v w
    choose hit (fun _ => pure w) (fun _ => parentSearch vertices M r v ws)

 theorem parentSearch_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (M : BoolMatrix n) (r v : Fin n) (l : List (Fin n)) :
    (parentSearch vertices M r v l).cost ≤ (15*n^3+5*n^2+6*n+9)*l.length+1 := by
  induction l with
  | nil => simp [parentSearch]
  | cons w ws ih =>
    have h := incomingQuery_cost vertices hl M r v w
    simp only [parentSearch,Run.cost_bind,emit_cost,choose_cost,Run.cost_pure,List.length_cons]
    split_ifs <;> nlinarith

 theorem parentSearch_value (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (M : BoolMatrix n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : ∀ u v, M[u][v] = decide (G.Adj u v))
    (r v w : Fin n) (l : List (Fin n)) (hw : w∈l) (hg : Incoming G r v w)
    (hu : ∀ z, Incoming G r v z → z=w) :
    (parentSearch vertices M r v l).value = w := by
  induction l with
  | nil => simp at hw
  | cons z zs ih =>
    simp only [parentSearch,Run.value_bind,emit_value,choose_value,Run.value_pure,
      incomingQuery_value vertices complete M G hM]
    by_cases hz : Incoming G r v z
    · simp only [decide_eq_true hz,if_true]
      exact hu z hz
    · simp only [decide_eq_false hz, Bool.false_eq_true,if_false]
      apply ih
      exact (List.mem_cons.mp hw).resolve_left (fun he => hz (he ▸ hg))

def parentCell (vertices : List (Fin n)) (M : BoolMatrix n) (r v : Fin n) : Run (Fin n) := do
  let atRoot ← eqN v.val r.val
  choose atRoot (fun _ => pure r) (fun _ => parentSearch vertices M r v vertices)

 theorem parentCell_value (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (M : BoolMatrix n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : ∀ u v, M[u][v] = decide (G.Adj u v)) (hG : G.IsTree) (r v : Fin n) :
    (parentCell vertices M r v).value = parentExec G r hG v := by
  by_cases hv : v=r
  · subst v; simp [parentCell,eqN,parentExec]
  · have hv' : v.val ≠ r.val := fun h => hv (Fin.ext h)
    simp only [parentCell,Run.value_bind,eqN,emit_value,choose_value,
      decide_eq_false hv',Bool.false_eq_true,if_false]
    obtain ⟨E⟩ := exists_rootedEdgeEncoding G r hG
    rw [parentExec_eq G r hG E]
    exact parentSearch_value vertices complete M G hM r v (E.parent v) vertices
      (complete _) ((incoming_iff_parent G r E v _ hv).mpr rfl)
      (fun z hz => ((incoming_iff_parent G r E v z hv).mp hz).symm)

 theorem parentCell_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (M : BoolMatrix n) (r v : Fin n) :
    (parentCell vertices M r v).cost ≤ (15*n^3+5*n^2+6*n+9)*n+3 := by
  have h := parentSearch_cost vertices hl M r v vertices
  rw [hl] at h
  simp only [parentCell,Run.cost_bind,eqN,emit_cost,emit_value,choose_cost,Run.cost_pure]
  split_ifs <;> omega

def parentArray (vertices : List (Fin n)) (M : BoolMatrix n) (r : Fin n) : Run (Vector (Fin n) n) :=
  tabulate r (parentCell vertices M r) vertices

 theorem parentArray_value (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (M : BoolMatrix n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : ∀ u v, M[u][v] = decide (G.Adj u v)) (hG : G.IsTree) (r v : Fin n) :
    (parentArray vertices M r).value[v] = parentExec G r hG v := by
  rw [parentArray,tabulate_get _ _ _ v (complete v)]
  exact parentCell_value vertices complete M G hM hG r v

 theorem parentArray_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (M : BoolMatrix n) (r : Fin n) :
    (parentArray vertices M r).cost ≤ 15*n^5+5*n^4+6*n^3+9*n^2+5*n+2 := by
  have h := tabulate_cost r (parentCell vertices M r) vertices
    ((15*n^3+5*n^2+6*n+9)*n+3) (fun v _ => parentCell_cost vertices hl M r v)
  rw [hl] at h
  calc
    _ ≤ (((15*n^3+5*n^2+6*n+9)*n+3)+2)*n+2 := h
    _ = _ := by ring

def ancestryCell (vertices : List (Fin n)) (M : BoolMatrix n) (P : Vector (Fin n) n)
    (r a v : Fin n) : Run Bool := do
  let atRoot ← eqN a.val r.val
  choose atRoot (fun _ => pure true) (fun _ => do
    let pa ← read P a
    let reachable ← bfs vertices (deletedAdj M pa a) r v
    notB reachable)

 theorem ancestryCell_value (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (M : BoolMatrix n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : ∀ u v, M[u][v] = decide (G.Adj u v)) (hG : G.IsTree)
    (P : Vector (Fin n) n) (r : Fin n) (hP : ∀ v, P[v] = parentExec G r hG v)
    (a v : Fin n) :
    (ancestryCell vertices M P r a v).value = ancestryBool G r hG a v := by
  simp only [ancestryCell,Run.value_bind,eqN,emit_value,choose_value,Run.value_pure,read,notB]
  rw [bfs_correct vertices complete _ (G.deleteEdges {s(P[a],a)})
    (deletedAdj_value M G hM _ _)]
  simp [ancestryBool,hP,Fin.ext_iff]

 theorem ancestryCell_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (M : BoolMatrix n) (P : Vector (Fin n) n) (r a v : Fin n) :
    (ancestryCell vertices M P r a v).cost ≤ 15*n^3+5*n^2+6*n+8 := by
  have h := bfs_cost vertices hl (deletedAdj M P[a] a) 11
    (fun _ _ => (deletedAdj_cost M _ _ _ _).le) r v
  simp only [ancestryCell,Run.cost_bind,eqN,emit_cost,emit_value,choose_cost,
    Run.cost_pure,read,notB]
  split_ifs <;> omega

def ancestryArray (vertices : List (Fin n)) (M : BoolMatrix n) (P : Vector (Fin n) n)
    (r : Fin n) : Run (BoolMatrix n) := do
  let placeholder ← read M r
  tabulate placeholder (fun a => tabulate false (ancestryCell vertices M P r a) vertices) vertices

 theorem ancestryArray_value (vertices : List (Fin n)) (complete : ∀ v, v∈vertices)
    (M : BoolMatrix n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : ∀ u v, M[u][v] = decide (G.Adj u v)) (hG : G.IsTree)
    (P : Vector (Fin n) n) (r : Fin n) (hP : ∀ v, P[v] = parentExec G r hG v)
    (a v : Fin n) :
    (ancestryArray vertices M P r).value[a][v] = ancestryBool G r hG a v := by
  simp only [ancestryArray,Run.value_bind,read,emit_value,
    tabulate_get _ _ _ a (complete a),tabulate_get _ _ _ v (complete v)]
  exact ancestryCell_value vertices complete M G hM hG P r hP a v

 theorem ancestryArray_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (M : BoolMatrix n) (P : Vector (Fin n) n) (r : Fin n) :
    (ancestryArray vertices M P r).cost ≤ 15*n^5+5*n^4+6*n^3+10*n^2+4*n+3 := by
  have hrow (a : Fin n) := tabulate_cost false (ancestryCell vertices M P r a) vertices
    (15*n^3+5*n^2+6*n+8) (fun v _ => ancestryCell_cost vertices hl M P r a v)
  simp only [hl] at hrow
  have hall := tabulate_cost M[r]
    (fun a => tabulate false (ancestryCell vertices M P r a) vertices) vertices
    ((15*n^3+5*n^2+6*n+10)*n+2) (fun a _ => hrow a)
  rw [hl] at hall
  simp only [ancestryArray,Run.cost_bind,read,emit_cost,emit_value]
  calc
    _ ≤ 1+(((15*n^3+5*n^2+6*n+10)*n+2)+2)*n+2 := by omega
    _ = _ := by ring

def prepare (vertices : List (Fin n)) (M : BoolMatrix n) (r : Fin n) :
    Run (Vector (Fin n) n × BoolMatrix n) := do
  let P ← parentArray vertices M r
  let A ← ancestryArray vertices M P r
  pure (P,A)

 theorem prepare_cost (vertices : List (Fin n)) (hl : vertices.length=n)
    (M : BoolMatrix n) (r : Fin n) :
    (prepare vertices M r).cost ≤ 30*n^5+10*n^4+12*n^3+19*n^2+9*n+5 := by
  have hp := parentArray_cost vertices hl M r
  have ha := ancestryArray_cost vertices hl M (parentArray vertices M r).value r
  simp only [prepare,Run.cost_bind,Run.cost_pure]
  omega

end ExactPath.OrderedPattern.Scheduling.Operational
