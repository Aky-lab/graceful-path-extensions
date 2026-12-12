import ExactPath.OrderedSchedulingOperationalNumeric

/-! An actual primitive program for all threshold sums. No fixed per-job
reserve is used: the bounds below count the emitted primitive trace. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ}

def equalBool (a b : Bool) : Run Bool := do
  let both ← andB a b
  let na ← notB a
  let nb ← notB b
  let neither ← andB na nb
  orB both neither

@[simp] theorem equalBool_value (a b : Bool) : (equalBool a b).value = decide (a=b) := by
  cases a <;> cases b <;> rfl
@[simp] theorem equalBool_cost (a b : Bool) : (equalBool a b).cost = 5 := by
  simp [equalBool,andB,notB,orB]

def demandScan (S : Vector Bool n) (P D : Vector ℚ n) (side : Bool) (threshold : ℚ) :
    List (Fin n) → Run ℚ
  | [] => emit .loop 0
  | w::ws => do
    let _ ← emit .loop ()
    let sw ← read S w
    let same ← equalBool sw side
    let dw ← read D w
    let before ← leQ dw threshold
    let hit ← andB same before
    let pw ← read P w
    let term ← choose hit (fun _ => pure pw) (fun _ => pure 0)
    let tail ← demandScan S P D side threshold ws
    addQ term tail

 theorem demandScan_cost (S : Vector Bool n) (P D : Vector ℚ n) (side : Bool)
    (threshold : ℚ) (l : List (Fin n)) :
    (demandScan S P D side threshold l).cost = 13*l.length+1 := by
  induction l with
  | nil => simp [demandScan]
  | cons w ws ih =>
    simp only [demandScan,Run.cost_bind,emit_cost,read,equalBool_cost,leQ,andB,
      choose_cost,Run.cost_pure,ite_self,addQ,ih,List.length_cons]
    omega

 theorem demandScan_value (S : Vector Bool n) (P D : Vector ℚ n) (side : Bool)
    (threshold : ℚ) (l : List (Fin n)) :
    (demandScan S P D side threshold l).value =
      (l.map (fun w => if S[w]=side ∧ D[w]≤threshold then P[w] else 0)).sum := by
  induction l with
  | nil => simp [demandScan]
  | cons w ws ih => simp [demandScan,read,leQ,andB,addQ,ih]

def thresholdCell (vertices : List (Fin n)) (S : Vector Bool n) (P D : Vector ℚ n)
    (r v : Fin n) : Run Bool := do
  let root ← eqN v.val r.val
  choose root (fun _ => pure true) (fun _ => do
    let side ← read S v
    let threshold ← read D v
    let demand ← demandScan S P D side threshold vertices
    leQ demand threshold)

 theorem thresholdCell_cost (vertices : List (Fin n)) (S : Vector Bool n)
    (P D : Vector ℚ n) (r v : Fin n) :
    (thresholdCell vertices S P D r v).cost ≤ 13*vertices.length+6 := by
  simp only [thresholdCell,Run.cost_bind,eqN,emit_cost,choose_cost,Run.cost_pure,
    read,emit_value,demandScan_cost,leQ]
  split_ifs <;> omega

 theorem thresholdCell_value (vertices : List (Fin n)) (S : Vector Bool n)
    (P D : Vector ℚ n) (r v : Fin n) :
    (thresholdCell vertices S P D r v).value = true ↔
      v≠r → (vertices.map (fun w => if S[w]=S[v] ∧ D[w]≤D[v] then P[w] else 0)).sum ≤ D[v] := by
  by_cases hv : v=r
  · simp [thresholdCell,eqN,hv]
  · have hv' : v.val ≠ r.val := fun h => hv (Fin.ext h)
    simp [thresholdCell,eqN,read,demandScan_value,leQ,hv',hv]

def allThresholds (vertices : List (Fin n)) (S : Vector Bool n) (P D : Vector ℚ n)
    (r : Fin n) : List (Fin n) → Run Bool
  | [] => emit .loop true
  | v::vs => do
    let _ ← emit .loop ()
    let good ← thresholdCell vertices S P D r v
    let rest ← allThresholds vertices S P D r vs
    andB good rest

 theorem allThresholds_cost (vertices : List (Fin n)) (S : Vector Bool n)
    (P D : Vector ℚ n) (r : Fin n) (l : List (Fin n)) :
    (allThresholds vertices S P D r l).cost ≤ (13*vertices.length+8)*l.length+1 := by
  induction l with
  | nil => simp [allThresholds]
  | cons v vs ih =>
    have h := thresholdCell_cost vertices S P D r v
    simp only [allThresholds,Run.cost_bind,emit_cost,andB,List.length_cons]
    nlinarith

 theorem allThresholds_value (vertices : List (Fin n)) (S : Vector Bool n)
    (P D : Vector ℚ n) (r : Fin n) (l : List (Fin n)) :
    (allThresholds vertices S P D r l).value=true ↔
      ∀ v∈l, v≠r →
        (vertices.map (fun w => if S[w]=S[v] ∧ D[w]≤D[v] then P[w] else 0)).sum ≤ D[v] := by
  induction l with
  | nil => simp [allThresholds]
  | cons v vs ih => simp [allThresholds,andB,thresholdCell_value,ih]

end ExactPath.OrderedPattern.Scheduling.Operational
