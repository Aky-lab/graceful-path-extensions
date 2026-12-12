import ExactPath.OrderedSchedulingPreprocessingCost
import ExactPath.OrderedSchedulingFastChild

/-! # Counted materialization of rational deadline inputs -/
namespace ExactPath.OrderedPattern.Scheduling.DeadlinePreparation
open Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {r : Fin n}
  (E : RootedEdgeEncoding G r)

def vertexLength (p : G.edgeSet → ℚ) (v : Fin n) : ℚ :=
  if hv : v ≠ r then p (E.edge ⟨v,hv⟩) else 0

 theorem vertexLength_child (p : G.edgeSet → ℚ) (e : G.edgeSet) :
    vertexLength E p (child E e).val = p e := by
  simp only [vertexLength, dif_pos (child E e).property]
  change p (E.edge (child E e)) = p e
  rw [child_edge]

section Proofs
attribute [local instance] Classical.propDecidable

/-- Expand actual side-job ancestor work to the original vertex index table. -/
theorem ancestorQ_vertices (side : G.edgeSet → Bool) (hs : RootSides G r side)
    (p : G.edgeSet → ℚ) (b : Bool) (x : Job G side b) :
    letI := jobOrder E side b;
    @Executable.ancestorQ (Job G side b) _ (jobOrder E side b) (jobDecidableLE E side b)
      (fun j => p j.edge) x =
    ∑ w ∈ univ.filter (fun w : Fin n => w ≠ r ∧ w ≠ (child E x.edge).val ∧
      E.Ancestor w (child E x.edge).val), vertexLength E p w := by
  classical
  letI := jobOrder E side b
  letI := jobDecidableLE E side b
  letI : DecidableLT (Job G side b) := decidableLTOfDecidableLE
  unfold Executable.ancestorQ
  apply Finset.sum_bij (fun j _ => (child E j.edge).val)
  · intro j hj
    have hlt : j < x := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, (child E j.edge).property, ?_, hlt.le⟩
    intro he
    have hc : child E j.edge = child E x.edge := Subtype.ext he
    have hej := E.edgeEquiv.symm.injective hc
    exact hlt.ne (Job.ext _ _ hej)
  · intro j hj k hk he
    apply Job.ext
    exact E.edgeEquiv.symm.injective (Subtype.ext he)
  · intro w hw
    obtain ⟨_,hwr,hwv,ha⟩ := mem_filter.mp hw
    let v : {v : Fin n // v ≠ r} := ⟨w,hwr⟩
    have hstrict : StrictAncestor G r (E.edge v).val x.edge.val := by
      rw [← child_edge E x.edge]
      apply (strictAncestor_iff_rooted_ancestor E v (child E x.edge)).mpr
      exact ⟨fun h => hwv (congrArg Subtype.val h), ha⟩
    have hside := side_strictAncestor E side hs (E.edge v) x.edge hstrict
    let j : Job G side b := ⟨E.edge v,hside.trans x.onSide⟩
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · apply lt_of_le_of_ne
      · change E.Ancestor (child E (E.edge v)).val (child E x.edge).val
        have hc : child E (E.edge v) = v := E.edgeEquiv.symm_apply_apply v
        rw [hc]; exact ha
      · intro hj
        have he := congrArg Job.edge hj
        have hc := congrArg (fun e => (child E e).val) he
        have hc' : child E (E.edge v) = v := E.edgeEquiv.symm_apply_apply v
        change (child E (E.edge v)).val = (child E x.edge).val at hc
        rw [hc'] at hc
        exact hwv hc
    · change (child E (E.edge v)).val = w
      exact congrArg Subtype.val (E.edgeEquiv.symm_apply_apply v)
  · intro j hj
    exact (vertexLength_child E p j.edge).symm

end Proofs

/-- All parent accesses in this interpretation are materialized table reads.
Each input vertex incurs a root test, parent/length access, edge construction,
selection, and output write; six units conservatively cover either branch. -/
def lengthTable (p : G.edgeSet → ℚ) : Vector ℚ n × ℕ :=
  (Vector.ofFn (vertexLength E p), 6*n)

/-- A full scan, including the root test, strictness test, ancestry read,
Boolean conjunctions, processing-time read, selection and rational addition. -/
def ancestorScan (r : Fin n) (A : Vector (Vector Bool n) n) (P : Vector ℚ n)
    (v : Fin n) : List (Fin n) → ℚ × ℕ
  | [] => (0,0)
  | w::ws =>
    let tail := ancestorScan r A P v ws
    ((if w ≠ r ∧ w ≠ v ∧ A[w][v] = true then P[w] else 0) + tail.1, tail.2+8)

 theorem ancestorScan_cost (A : Vector (Vector Bool n) n) (P : Vector ℚ n)
    (v : Fin n) (l : List (Fin n)) : (ancestorScan r A P v l).2 = 8*l.length := by
  induction l with
  | nil => simp [ancestorScan]
  | cons w ws ih => simp [ancestorScan,ih]; omega

 theorem ancestorScan_value (A : Vector (Vector Bool n) n) (P : Vector ℚ n)
    (v : Fin n) (l : List (Fin n)) :
    (ancestorScan r A P v l).1 =
      (l.map (fun w => if w ≠ r ∧ w ≠ v ∧ A[w][v] = true then P[w] else 0)).sum := by
  induction l <;> simp_all [ancestorScan]

/-- The coefficient is computed once, outside this per-vertex routine. -/
def deadlineCell (A : Vector (Vector Bool n) n) (P : Vector ℚ n) (c : ℚ) (v : Fin n) : ℚ × ℕ :=
  let a := ancestorScan r A P v (List.finRange n)
  (a.1+c*P[v],a.2+3)

def deadlineTable (A : Vector (Vector Bool n) n) (P : Vector ℚ n) (eta : ℚ) : Vector ℚ n × ℕ :=
  let c := 1+1/(1+eta)
  let rows := Vector.ofFn (deadlineCell (r := r) A P c)
  (rows.map Prod.fst, (∑ v : Fin n, (rows[v].2+1))+3)

 theorem deadlineTable_cost (A : Vector (Vector Bool n) n) (P : Vector ℚ n) (eta : ℚ) :
    (deadlineTable (r := r) A P eta).2 = 8*n^2+4*n+3 := by
  simp [deadlineTable,deadlineCell,ancestorScan_cost]
  ring

 theorem ancestorScan_jobs (hG : G.IsTree) (A : Vector (Vector Bool n) n)
    (hA : ∀ a v, A[a][v] = ancestryBool G r hG a v)
    (P : Vector ℚ n) (p : G.edgeSet → ℚ) (hP : ∀ v, P[v] = vertexLength E p v)
    (side : G.edgeSet → Bool) (hs : RootSides G r side) (b : Bool) (x : Job G side b) :
    (ancestorScan r A P (fastChild E x.edge).val (List.finRange n)).1 =
      @Executable.ancestorQ (Job G side b) _ (jobOrder E side b) (jobDecidableLE E side b)
        (fun j => p j.edge) x := by
  classical
  rw [ancestorScan_value, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
  rw [ancestorQ_vertices E side hs, Finset.sum_filter]
  apply sum_congr rfl
  intro w _
  rw [fastChild_eq, hA, hP]
  have hb := ancestryBool_iff G r hG E w (child E x.edge).val
  simp only [hb]

 theorem deadlineTable_value (hG : G.IsTree) (A : Vector (Vector Bool n) n)
    (hA : ∀ a v, A[a][v] = ancestryBool G r hG a v)
    (P : Vector ℚ n) (p : G.edgeSet → ℚ) (hP : ∀ v, P[v] = vertexLength E p v)
    (side : G.edgeSet → Bool) (hs : RootSides G r side) (eta : ℚ)
    (b : Bool) (x : Job G side b) :
    (deadlineTable (r := r) A P eta).1[(fastChild E x.edge).val] =
      @Executable.ancestorQ (Job G side b) _ (jobOrder E side b) (jobDecidableLE E side b)
        (fun j => p j.edge) x + (1+1/(1+eta))*p x.edge := by
  simp only [deadlineTable, Vector.getElem_map, Vector.getElem_ofFn, deadlineCell]
  have he := ancestorScan_jobs E hG A hA P p hP side hs b x
  have hp : P[(fastChild E x.edge).val] = p x.edge := by
    rw [hP, fastChild_eq, vertexLength_child]
  simpa [deadlineTable,deadlineCell,he,hp] using congrArg
    (fun q : ℚ => q+(1+1/(1+eta))*p x.edge) he

end ExactPath.OrderedPattern.Scheduling.DeadlinePreparation
