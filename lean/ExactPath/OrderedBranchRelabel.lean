import ExactPath.OrderedBranchNamedTree

namespace ExactPath
namespace OrderedBranchPacketData

/-- Rename actual core edges; lengths and parent incidence determine the
simultaneous-subdivision graph, without any graph-isomorphism premise. -/
structure Naming (D F : OrderedBranchPacketData) where
  edge : D.E ≃ F.E
  length_eq : ∀ e, D.length e = F.length (edge e)
  parent_eq : ∀ e, (D.parent e).map edge = F.parent (edge e)

namespace Naming

variable {D F : OrderedBranchPacketData}

def vertex (N : Naming D F) : D.Vertex ≃ F.Vertex :=
  Equiv.optionCongr (Equiv.sigmaCongr N.edge (fun e => finCongr (N.length_eq e)))

theorem parent_none (N : Naming D F) (e : D.E) :
    F.parent (N.edge e)=none ↔ D.parent e=none := by
  rw [← N.parent_eq]
  simp

theorem parent_some (N : Naming D F) (e f : D.E) :
    F.parent (N.edge e)=some (N.edge f) ↔ D.parent e=some f := by
  rw [← N.parent_eq]
  cases hp : D.parent e <;> simp

/-- Construct the subdivision graph isomorphism from ordinary edge naming
and parent/length identities alone. -/
def graphIso (N : Naming D F) : D.graph ≃g F.graph where
  toEquiv := N.vertex
  map_rel_iff' := by
    intro x y
    change F.graph.Adj (N.vertex x) (N.vertex y) ↔ D.graph.Adj x y
    cases x with
    | none => cases y with
      | none => rfl
      | some y =>
        rcases y with ⟨e,i⟩
        simpa [vertex, graph, Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft] using and_congr (N.parent_none e) (Iff.rfl : i.val=0 ↔ i.val=0)
    | some x =>
      rcases x with ⟨e,i⟩
      cases y with
      | none =>
        simpa [vertex, graph, Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft] using and_congr (N.parent_none e) (Iff.rfl : i.val=0 ↔ i.val=0)
      | some y =>
        rcases y with ⟨f,j⟩
        simp [vertex, graph, Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft, N.parent_some, ← N.length_eq]

end Naming
end OrderedBranchPacketData

/-- A source target with named edges inherits the exact balanced labeling
once its ordinary oriented edge enumeration has been checked. No labeling,
port-equation, or graph-isomorphism field is accepted. -/
theorem orderedBranchNamed_source_alpha (a : ℕ) (ha : 0<a)
    (right left : List OrderedBranchStep)
    (hr : (orderedBranchRightHistory a).admissible right)
    (hl : orderedBranchLeftHistory.admissible left)
    (D : OrderedBranchPacketData)
    (N : OrderedBranchPacketData.Naming (orderedBranchNamedTree a ha right left).data D) :
    ∃ F : AlphaLabeling D.graph (2*(a+orderedBranchWidth right+orderedBranchWidth left)-1),
      F.cut = a+orderedBranchWidth right+orderedBranchWidth left := by
  obtain ⟨F,hF⟩ := orderedBranchNamed_balanced_alpha a ha right left hr hl
  exact ⟨F.pullback N.graphIso.symm, hF⟩

end ExactPath
