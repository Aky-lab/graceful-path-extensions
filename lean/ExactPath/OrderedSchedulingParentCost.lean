import ExactPath.OrderedSchedulingIndexedTarget

/-! # Counted finite unique-parent search
Each query returns the edge-deletion reachability answer with its own certified
cost. The search adds one adjacency query, one Boolean conjunction and one
loop/branch step per candidate. It stops at the first incoming neighbor.
-/
namespace ExactPath.OrderedPattern.Scheduling.ParentCost
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (r : Fin n) (query : Fin n → Fin n → Bool × ℕ)

def search (v : Fin n) : List (Fin n) → Option (Fin n) × ℕ
  | [] => (none,0)
  | w::ws =>
    let q := query v w
    if G.Adj v w ∧ q.1 = true then (some w,q.2+3)
    else let tail := search v ws; (tail.1,q.2+3+tail.2)

 theorem search_cost (B : ℕ) (hq : ∀ v w, (query v w).2 ≤ B)
    (v : Fin n) (l : List (Fin n)) : (search G query v l).2 ≤ (B+3)*l.length := by
  induction l with
  | nil => simp [search]
  | cons w ws ih =>
    have h := hq v w
    simp only [search,List.length_cons]
    split_ifs <;> nlinarith

 theorem search_some (v w : Fin n) (l : List (Fin n))
    (hw : w ∈ l) (hgood : G.Adj v w ∧ (query v w).1 = true)
    (hunique : ∀ z ∈ l, G.Adj v z ∧ (query v z).1 = true → z=w) :
    (search G query v l).1 = some w := by
  induction l with
  | nil => simp at hw
  | cons a as ih =>
    simp only [search]
    split_ifs with ha
    · exact congrArg some (hunique a (by simp) ha)
    · apply ih
      · rcases List.mem_cons.mp hw with h | h
        · subst a; exact (ha hgood).elim
        · exact h
      · exact fun z hz => hunique z (by simp [hz])

/-- Root fixed directly; all other vertices use bounded finite search. -/
def parent (v : Fin n) : Fin n × ℕ :=
  if v=r then (r,1)
  else let z := search G query v (List.finRange n); (z.1.getD r,z.2+1)

 theorem parent_value (hG : G.IsTree)
    (hq : ∀ v w, (query v w).1 = reachableBool (G.deleteEdges {s(v,w)}) r w)
    (v : Fin n) : (parent G r query v).1 = parentExec G r hG v := by
  unfold parent
  split_ifs with hv
  · subst v; simp [parentExec]
  · obtain ⟨E⟩ := exists_rootedEdgeEncoding G r hG
    have hgood : G.Adj v (E.parent v) ∧ (query v (E.parent v)).1 = true := by
      rw [hq]
      exact (incoming_iff_parent G r E v _ hv).mpr rfl
    have hunique : ∀ z ∈ List.finRange n,
        G.Adj v z ∧ (query v z).1 = true → z=E.parent v := by
      intro z _ hz
      rw [hq] at hz
      exact ((incoming_iff_parent G r E v z hv).mp hz).symm
    dsimp only
    rw [search_some G query v (E.parent v) _ (by simp) hgood hunique]
    simpa using (parentExec_eq G r hG E v).symm

 theorem parent_cost (B : ℕ) (hq : ∀ v w, (query v w).2 ≤ B) (v : Fin n) :
    (parent G r query v).2 ≤ (B+3)*n+1 := by
  unfold parent
  split_ifs
  · omega
  · dsimp only
    have h := search_cost G query B hq v (List.finRange n)
    simp only [List.length_finRange] at h
    omega

/-- Materialize all parent results once before exposing their value table. -/
def table : Vector (Fin n) n × ℕ :=
  let entries := Vector.ofFn (parent G r query)
  (entries.map Prod.fst, (entries.toList.map Prod.snd).sum + n)

 theorem table_value (hG : G.IsTree)
    (hq : ∀ v w, (query v w).1 = reachableBool (G.deleteEdges {s(v,w)}) r w)
    (v : Fin n) : (table G r query).1[v.val] = parentExec G r hG v := by
  simp only [table, Vector.getElem_map, Vector.getElem_ofFn]
  exact parent_value G r query hG hq v

 theorem table_cost (B : ℕ) (hq : ∀ v w, (query v w).2 ≤ B) :
    (table G r query).2 ≤ n*((B+3)*n+2) := by
  have hsum : ((Vector.ofFn (parent G r query)).toList.map Prod.snd).sum ≤
      n*((B+3)*n+1) := by
    rw [Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn]
    calc
      ∑ i : Fin n, (parent G r query i).2 ≤ ∑ _i : Fin n, ((B+3)*n+1) :=
        Finset.sum_le_sum (fun i _ => parent_cost G r query B hq i)
      _ = n*((B+3)*n+1) := by simp
  change ((Vector.ofFn (parent G r query)).toList.map Prod.snd).sum+n ≤ _
  nlinarith

end ExactPath.OrderedPattern.Scheduling.ParentCost
