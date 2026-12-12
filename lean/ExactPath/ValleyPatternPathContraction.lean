import ExactPath.ValleyPatternContraction

/-! # Actual simple paths under tree edge contraction
The construction erases precisely the contracted edges, preserving the source
order. Its edge list and vertex support are proved from the source walk.
-/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (K : Set (Sym2 V))
variable (hG : G.IsAcyclic) (hK : K ⊆ G.edgeSet)

attribute [local instance] Classical.propDecidable
noncomputable def contractWalk {a b : V} (p : G.Walk a b) :
    (quotient G K).Walk (componentOf G K a) (componentOf G K b) :=
  match p with
  | .nil => .nil
  | @SimpleGraph.Walk.cons _ _ a v b h p =>
    if hk : s(a,v) ∈ K then .cons (quotient_adj_of_selected G K hG hK hk)
      (contractWalk p)
    else (contractWalk p).copy (SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.deleteEdges_adj.mpr ⟨h,hk⟩).reachable)).symm rfl

 theorem contractWalk_edges {a b : V} (p : G.Walk a b) :
    (contractWalk G K hG hK p).edges =
      (p.edges.filter (fun e => decide (e ∈ K))).map (Sym2.map (componentOf G K)) := by
  classical
  induction p with
  | nil => rfl
  | @cons a v b h p ih =>
    by_cases hk : s(a,v) ∈ K
    · simp [contractWalk,hk,SimpleGraph.Walk.edges_cons,ih]
    · simp [contractWalk,hk,SimpleGraph.Walk.edges_cons,ih]

/-- Every point on the quotient walk is precisely a component met by the
original walk; stutter erasure does not lose endpoint components. -/
theorem mem_contractWalk_support {a b : V} (p : G.Walk a b) (c : Component G K) :
    c ∈ (contractWalk G K hG hK p).support ↔
      ∃ v ∈ p.support, componentOf G K v = c := by
  classical
  induction p with
  | nil => simp [contractWalk,eq_comm]
  | @cons a v b h p ih =>
    by_cases hk : s(a,v) ∈ K
    · simp [contractWalk,hk,ih,eq_comm]
    · have he : componentOf G K a = componentOf G K v :=
        SimpleGraph.ConnectedComponent.sound
          ((SimpleGraph.deleteEdges_adj.mpr ⟨h,hk⟩).reachable)
      simp only [contractWalk,dif_neg hk,SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_cons, List.mem_cons, exists_prop]
      rw [ih]
      constructor
      · rintro ⟨x,hx,hxc⟩
        exact ⟨x,Or.inr hx,hxc⟩
      · rintro ⟨x,hx,hxc⟩
        rcases hx with rfl | hx
        · exact ⟨v,p.start_mem_support,he.symm.trans hxc⟩
        · exact ⟨x,hx,hxc⟩

 theorem contractWalk_isTrail {a b : V} (p : G.Walk a b) (hp : p.IsTrail) :
    (contractWalk G K hG hK p).IsTrail := by
  classical
  rw [SimpleGraph.Walk.isTrail_def,contractWalk_edges]
  apply List.Nodup.map_on
  · intro e he f hf hef
    exact selected_edge_map_injective G K hG hK
      (of_decide_eq_true (List.mem_filter.mp he).2) (of_decide_eq_true (List.mem_filter.mp hf).2) hef
  · exact ((SimpleGraph.Walk.isTrail_def p).mp hp).filter _

/-- Actual simple paths remain simple after contraction, without a supplied
path model or an arbitrary choice of quotient traversal. -/
theorem contractWalk_isPath [Finite V] (hT : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) :
    (contractWalk G K hG hK p).IsPath :=
  ((quotient_isTree G K hT hK).isAcyclic.isPath_iff_isTrail _).mpr
    (contractWalk_isTrail G K hG hK p hp.isTrail)

end ExactPath.ValleyPattern
