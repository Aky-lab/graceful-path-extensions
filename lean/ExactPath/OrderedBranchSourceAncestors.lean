import ExactPath.OrderedBranchSourceEmbedding

namespace ExactPath
namespace OrderedBranchPacketData

/-- An edge is ancestral to another when iterating its parent pointers
reaches it. Reflexivity includes an edge itself at its distal endpoint. -/
def Ancestor (D : OrderedBranchPacketData) (a b : D.E) : Prop :=
  Relation.ReflTransGen (fun x y => D.parent x = some y) b a

namespace SourceEmbedding

variable {D F : OrderedBranchPacketData}

/-- Parent closure prevents an ancestral path from leaving the enumerated
source edges. This supplies the reflection direction, not just preservation. -/
theorem parentPath_reflect (A : SourceEmbedding D F) {b : D.E} {y : F.E}
    (h : Relation.ReflTransGen (fun x y => F.parent x=some y) (A.edge b) y) :
    ∃ d, A.edge d=y ∧ Relation.ReflTransGen (fun x y => D.parent x=some y) b d := by
  induction h with
  | refl => exact ⟨b,rfl,.refl⟩
  | @tail c y h hc ih =>
    obtain ⟨d,hd,hpath⟩ := ih
    have hp : (D.parent d).map A.edge = some y := by rw [A.parent_eq,hd,hc]
    obtain ⟨e,he,hey⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨e,hey,hpath.tail he⟩

/-- Nonancestor tests are invariant under the source edge embedding. -/
theorem ancestor_iff (A : SourceEmbedding D F) (a b : D.E) :
    F.Ancestor (A.edge a) (A.edge b) ↔ D.Ancestor a b := by
  constructor
  · intro h
    obtain ⟨d,hd,hpath⟩ := A.parentPath_reflect h
    have hd' : d=a := A.edge.injective hd
    simpa [hd'] using hpath
  · intro h
    exact h.lift A.edge (by
      intro x y hxy
      rw [← A.parent_eq,hxy]
      rfl)

/-- If a source edge has not yet been enumerated, it cannot be an ancestor
of any existing edge; this is the combinatorial fact used when appending. -/
theorem fresh_not_ancestor (A : SourceEmbedding D F) {e : F.E}
    (fresh : e ∉ Set.range A.edge) (b : D.E) : ¬ F.Ancestor e (A.edge b) := by
  intro h
  obtain ⟨d,hd,_⟩ := A.parentPath_reflect h
  exact fresh ⟨d,hd⟩

end SourceEmbedding
end OrderedBranchPacketData
end ExactPath
