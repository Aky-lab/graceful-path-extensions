import ExactPath.OrderedSchedulingOperationalCandidates

/-! Proof-only identification of the materialized bits with all root-side
choices. The executable algorithm never evaluates the extensions below. -/
namespace ExactPath.OrderedPattern.Scheduling.Operational
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {r : Fin n}
  (E : RootedEdgeEncoding G r)

noncomputable def incidenceChild (e : G.incidenceSet r) :=
  child E ⟨e.val,G.incidenceSet_subset r e.property⟩

 theorem incidenceChild_adj (e : G.incidenceSet r) : G.Adj r (incidenceChild E e).val := by
  let f : G.edgeSet := ⟨e.val,G.incidenceSet_subset r e.property⟩
  have he : (E.edge (child E f)).val ∈ G.incidenceSet r := by rw [child_edge];exact e.property
  have hm := G.edge_mem_incidenceSet_iff.mp he
  simp only [RootedEdgeEncoding.edge,Sym2.mem_iff] at hm
  have hp : E.parent (child E f).val=r := by
    rcases hm with h | h
    · exact h.symm
    · exact False.elim ((child E f).property h.symm)
  have h := E.parent_adj (child E f).property
  rw [hp] at h
  exact h

noncomputable def incidenceIndex (hdeg : G.degree r≤3) (e : G.incidenceSet r) : Fin 3 :=
  ⟨neighborRank G r (incidenceChild E e).val,
    neighborRank_lt_three G hdeg (incidenceChild_adj E e)⟩

 theorem incidenceIndex_injective (hdeg : G.degree r≤3) :
    Function.Injective (incidenceIndex E hdeg) := by
  intro e f h
  have hv := neighborRank_injective G (incidenceChild_adj E e) (incidenceChild_adj E f)
    (congrArg Fin.val h)
  have hc : incidenceChild E e=incidenceChild E f := Subtype.ext hv
  have he := E.edgeEquiv.symm.injective hc
  exact Subtype.ext (congrArg (fun x : G.edgeSet => x.val) he)

noncomputable def maskBits (hdeg : G.degree r≤3) (mask : Vector Bool 3) : G.incidenceSet r → Bool :=
  fun e => mask[incidenceIndex E hdeg e]

 theorem maskBits_surjective (hdeg : G.degree r≤3) (bits : G.incidenceSet r → Bool) :
    ∃ mask∈masks.value, maskBits E hdeg mask=bits := by
  classical
  let mask := Vector.ofFn (Function.extend (incidenceIndex E hdeg) bits (fun _ => false))
  refine ⟨mask,masks_complete mask,?_⟩
  funext e
  simpa [maskBits,mask] using (incidenceIndex_injective E hdeg).extend_apply bits (fun _ => false) e

 theorem branchIndices_value (hG : G.IsTree) (M : BoolMatrix n)
    (hM : ∀ u v, M[u][v]=decide (G.Adj u v)) (P : Vector (Fin n) n)
    (hP : ∀ v, P[v]=parentExec G r hG v) (a : {v : Fin n // v≠r}) :
    (branchIndices (List.finRange n) M P r (n*n+n+1)).value[a.val] =
      neighborRank G r (branchChild (computedEncoding G hG r) a).val := by
  rw [branchIndices,tabulate_get _ _ _ a.val (by simp)]
  have hp : ∀ v, P[v]=(computedEncoding G hG r).parent v := hP
  have hrank := BranchCost.computedRank_le G hG r a.val
  have hn : a.val.val ≠ r.val := fun h => a.property (Fin.ext h)
  simp only [indexCell,Run.value_bind,eqN,emit_value,choose_value,decide_eq_false hn,
    Bool.false_eq_true,if_false]
  rw [branchWalk_correct (computedEncoding G hG r) P hp _ a (by
    change computedRank G hG r a.val < n*n+n+1;omega)]
  exact neighborIndex_rank M G hM r _

 theorem materialized_side (hG : G.IsTree) (M : BoolMatrix n)
    (hM : ∀ u v, M[u][v]=decide (G.Adj u v)) (P : Vector (Fin n) n)
    (hP : ∀ v, P[v]=parentExec G r hG v) (hdeg : G.degree r≤3)
    (mask : Vector Bool 3) (e : G.edgeSet) :
    (sideArray (List.finRange n)
      (branchIndices (List.finRange n) M P r (n*n+n+1)).value mask).value[
        (child (computedEncoding G hG r) e).val] =
      sideFromBits (computedEncoding G hG r) (maskBits (computedEncoding G hG r) hdeg mask) e := by
  let F := computedEncoding G hG r
  rw [sideArray_value _ (by simp),branchIndices_value hG M hM P hP]
  have hlt := neighborRank_lt_three G hdeg (branchChild_adj F (child F e))
  dsimp [F] at hlt
  rw [dif_pos hlt]
  unfold sideFromBits maskBits incidenceIndex incidenceChild branchChild
  rw [childExec_eq]
  rfl

end ExactPath.OrderedPattern.Scheduling.Operational
