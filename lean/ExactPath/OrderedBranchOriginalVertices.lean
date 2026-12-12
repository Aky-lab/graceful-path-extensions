import ExactPath.OrderedBranchPackets

namespace ExactPath

/-- At unit lengths the simultaneous-subdivision vertex set consists exactly
of the original vertices, with the root and every nonroot name retained. -/
noncomputable def orderedBranchUnitVertexEquiv {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) :
    (Option (Σ _ : {v : V // v≠r}, Fin 1)) ≃ V := by
  classical
  exact
    { toFun := fun x => match x with | none => r | some ⟨e,_⟩ => e.val
      invFun := fun v => if h : v=r then none else some ⟨⟨v,h⟩,(0 : Fin 1)⟩
      left_inv := by
        intro x
        cases x with
        | none => simp
        | some x =>
          rcases x with ⟨e,i⟩
          have hi : i=(0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
          subst i
          simp [e.property]
      right_inv := by intro v; by_cases h : v=r <;> simp [h] }

set_option maxHeartbeats 10000
/-- The independent adjacency genuinely specializes to the supplied actual
rooted graph, rather than to an unrelated tree with the same vertex count. -/
noncomputable def orderedBranchUnitGraphIso {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) :
    (OrderedBranchPacketData.ofRooted R (fun _ => 1) (fun _ => Nat.zero_lt_one)).graph ≃g G where
  toEquiv := orderedBranchUnitVertexEquiv R
  map_rel_iff' := by
    classical
    intro x y
    change Option (Σ _ : {v : V // v≠r}, Fin 1) at x y
    change G.Adj (orderedBranchUnitVertexEquiv R x) (orderedBranchUnitVertexEquiv R y) ↔ _
    cases x with
    | none =>
      cases y with
      | none => change G.Adj r r ↔ False; simp
      | some y =>
        rcases y with ⟨e,i⟩
        have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
        subst i
        change G.Adj r e.val ↔ _
        rw [R.adj_iff]
        dsimp only [OrderedBranchPacketData.graph, OrderedBranchPacketData.ofRooted]
        by_cases hp : R.parent e.val=r <;> simp [hp, e.property]
    | some x =>
      rcases x with ⟨e,i⟩
      have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
      subst i
      cases y with
      | none =>
        change G.Adj e.val r ↔ _
        rw [R.adj_iff]
        dsimp only [OrderedBranchPacketData.graph, OrderedBranchPacketData.ofRooted]
        by_cases hp : R.parent e.val=r <;> simp [hp, e.property]
      | some y =>
        rcases y with ⟨f,j⟩
        have hj : j=(0 : Fin 1) := Subsingleton.elim _ _
        subst j
        change G.Adj e.val f.val ↔ _
        rw [R.adj_iff]
        dsimp only [OrderedBranchPacketData.graph, OrderedBranchPacketData.ofRooted]
        by_cases hp : R.parent e.val=r <;> by_cases hq : R.parent f.val=r <;>
          simp [hp, hq, e.property, f.property, Ne.symm e.property,
            Ne.symm f.property, Subtype.ext_iff, or_comm]

end ExactPath
