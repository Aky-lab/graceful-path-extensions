import ExactPath.TreeBranchPatternSubdivisionLeaves
import ExactPath.TreeBranchPatternQuotientLeaves
import ExactPath.TreeBranchPatternGracefulQuotient

/-! Actual original root degree is unchanged by positive subdivisions. -/
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ExactPath.OrderedBranchPacketData

noncomputable def rootNeighborEquiv (D : OrderedBranchPacketData) :
    {e : D.E // D.parent e=none} ≃ D.graph.neighborSet none where
  toFun e := ⟨some ⟨e.val,pathFirst (D.positive e.val)⟩,e.property,rfl⟩
  invFun v := by
    rcases v with ⟨(_ | ⟨e,i⟩),h⟩
    · exact h.elim
    · exact ⟨e,h.1⟩
  left_inv := by intro e; rfl
  right_inv := by
    rintro ⟨(_ | ⟨e,i⟩),h⟩
    · exact h.elim
    · have hi : i=pathFirst (D.positive e) := Fin.ext h.2
      subst i
      rfl

 theorem root_degree (D : OrderedBranchPacketData) [Fintype D.E] :
    D.graph.degree none=Nat.card {e : D.E // D.parent e=none} := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]
  exact Fintype.card_congr (D.rootNeighborEquiv.symm)

end ExactPath.OrderedBranchPacketData
namespace ExactPath

 theorem orderedBranchSubdivision_root_degree {V : Type} [Fintype V]
    {G : SimpleGraph V} {r : V} (R : RootedEdgeEncoding G r)
    (length : {v : V // v≠r} → ℕ) (positive : ∀ e,0<length e) :
    (OrderedBranchPacketData.ofRooted R length positive).graph.degree none=G.degree r := by
  classical
  let D := OrderedBranchPacketData.ofRooted R length positive
  let U := OrderedBranchPacketData.ofRooted R (fun _=>1) (fun _=>Nat.zero_lt_one)
  have hc : D.graph.degree none=U.graph.degree none := by
    rw [D.root_degree,U.root_degree]
    rfl
  have hi := SimpleGraph.Iso.degree_eq (orderedBranchUnitGraphIso R) none
  have he : (orderedBranchUnitGraphIso R) none=r := rfl
  rw [he] at hi
  exact hc.trans hi.symm

end ExactPath
