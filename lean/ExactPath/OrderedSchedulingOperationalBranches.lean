import ExactPath.OrderedSchedulingOperationalPreprocessing
import ExactPath.OrderedSchedulingBranchCost

/-! Parent-table branch lookup with an explicit primitive trace. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ}

def repeatedAdd (a : ℕ) : ℕ → Run ℕ
  | 0 => emit .loop 0
  | k+1 => do
    let _ ← emit .loop ()
    let x ← repeatedAdd a k
    addN a x

 theorem repeatedAdd_value (a k : ℕ) : (repeatedAdd a k).value = a*k := by
  induction k <;> simp_all [repeatedAdd,addN,Nat.mul_succ]; omega
 theorem repeatedAdd_cost (a k : ℕ) : (repeatedAdd a k).cost = 2*k+1 := by
  induction k <;> simp_all [repeatedAdd,addN]; omega

def branchFuel (n : ℕ) : Run ℕ := do
  let sq ← repeatedAdd n n
  let x ← addN sq n
  addN x 1

@[simp] theorem branchFuel_value (n : ℕ) : (branchFuel n).value=n*n+n+1 := by
  simp [branchFuel,repeatedAdd_value,addN]
@[simp] theorem branchFuel_cost (n : ℕ) : (branchFuel n).cost=2*n+3 := by
  simp [branchFuel,repeatedAdd_cost,addN]

def branchWalk (P : Vector (Fin n) n) (r : Fin n) : ℕ → Fin n → Run (Fin n)
  | 0, _ => emit .loop r
  | k+1, v => do
    let _ ← emit .loop ()
    let p ← read P v
    let root ← eqN p.val r.val
    choose root (fun _ => pure v) (fun _ => branchWalk P r k p)

 theorem branchWalk_cost (P : Vector (Fin n) n) (r : Fin n) (k : ℕ) (v : Fin n) :
    (branchWalk P r k v).cost ≤ 4*k+1 := by
  induction k generalizing v with
  | zero => simp [branchWalk]
  | succ k ih =>
    have h := ih P[v]
    simp only [branchWalk,Run.cost_bind,emit_cost,read,eqN,choose_cost,Run.cost_pure,emit_value]
    split_ifs <;> omega

noncomputable def branchChild {G : SimpleGraph (Fin n)} {r : Fin n}
    (E : RootedEdgeEncoding G r) (a : {v : Fin n // v≠r}) : {v : Fin n // v≠r} :=
  child E ⟨(rootBranch E a).val, G.incidenceSet_subset r (rootBranch E a).property⟩

 theorem branchWalk_correct {G : SimpleGraph (Fin n)} {r : Fin n}
    (E : RootedEdgeEncoding G r) (P : Vector (Fin n) n) (hP : ∀ v, P[v]=E.parent v)
    (k : ℕ) (a : {v : Fin n // v≠r}) (hk : E.rank a.val<k) :
    (branchWalk P r k a.val).value = (branchChild E a).val := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [branchWalk,Run.value_bind,emit_value,read,eqN,choose_value,Run.value_pure]
    rw [hP]
    by_cases hp : E.parent a.val=r
    · simp only [hp,decide_true,if_true]
      have hb : rootBranch E a = ⟨(E.edge a).val,
          G.edge_mem_incidenceSet_iff.mpr (by simp [RootedEdgeEncoding.edge,hp])⟩ := by
        rw [rootBranch,dif_pos hp]
      unfold branchChild
      simp only [hb]
      exact (congrArg Subtype.val (E.edgeEquiv.symm_apply_apply a)).symm
    · have hp' : (E.parent a.val).val ≠ r.val := fun h => hp (Fin.ext h)
      simp only [Fin.val_inj, hp, decide_false, Bool.false_eq_true,if_false]
      have hlt := E.parent_lt a.val a.property
      rw [ih ⟨E.parent a.val,hp⟩ (by change E.rank (E.parent a.val)<k; omega)]
      have hb : rootBranch E a = rootBranch E ⟨E.parent a.val,hp⟩ := by
        rw [rootBranch,dif_neg hp]
      unfold branchChild
      simp only [hb]

 theorem branchChild_adj {G : SimpleGraph (Fin n)} {r : Fin n}
    (E : RootedEdgeEncoding G r) (a : {v : Fin n // v≠r}) :
    G.Adj r (branchChild E a).val := by
  let e : G.edgeSet := ⟨(rootBranch E a).val,G.incidenceSet_subset r (rootBranch E a).property⟩
  have he : (E.edge (child E e)).val ∈ G.incidenceSet r := by
    rw [child_edge]; exact (rootBranch E a).property
  have hm := (G.edge_mem_incidenceSet_iff).mp he
  simp only [RootedEdgeEncoding.edge,Sym2.mem_iff] at hm
  have hp : E.parent (child E e).val=r := by
    rcases hm with h | h
    · exact h.symm
    · exact False.elim ((child E e).property h.symm)
  have h := E.parent_adj (child E e).property
  rw [hp] at h
  exact h

/-- Count smaller root neighbours by reading the adjacency matrix, not by
calling a cardinality oracle. -/
def neighborIndex (M : BoolMatrix n) (r v : Fin n) : List (Fin n) → Run ℕ
  | [] => emit .loop 0
  | w::ws => do
    let _ ← emit .loop ()
    let adjacent ← readAdj M r w
    let before ← ltN w.val v.val
    let hit ← andB adjacent before
    let term ← choose hit (fun _ => pure 1) (fun _ => pure 0)
    let tail ← neighborIndex M r v ws
    addN term tail

 theorem neighborIndex_cost (M : BoolMatrix n) (r v : Fin n) (l : List (Fin n)) :
    (neighborIndex M r v l).cost = 7*l.length+1 := by
  induction l with
  | nil => simp [neighborIndex]
  | cons w ws ih =>
    simp only [neighborIndex,Run.cost_bind,emit_cost,readAdj_cost,ltN,andB,choose_cost,
      Run.cost_pure,ite_self,addN,ih,List.length_cons]
    omega

 theorem neighborIndex_value (M : BoolMatrix n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hM : ∀ u v, M[u][v]=decide (G.Adj u v)) (r v : Fin n) (l : List (Fin n)) :
    (neighborIndex M r v l).value = (l.map (fun w => if G.Adj r w ∧ w<v then 1 else 0)).sum := by
  induction l with
  | nil => simp [neighborIndex]
  | cons w ws ih =>
    simp only [neighborIndex,Run.value_bind,emit_value,readAdj_value,ltN,andB,choose_value,
      Run.value_pure,addN,ih,List.map_cons,List.sum_cons]
    rw [hM]
    simp

end ExactPath.OrderedPattern.Scheduling.Operational
