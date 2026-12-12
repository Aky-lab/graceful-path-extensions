import ExactPath.ValleyPatternPathContraction
import ExactPath.ValleyPatternPendantContraction

/-! # The actual contracted caterpillar spine
No path, representation, attachment map, or adjacency witness for the quotient
is assumed. All are constructed from the original simple spine and pendants.
-/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)

noncomputable def contractedSpine : Spine (quotient G K) where
  left := componentOf G K P.left
  right := componentOf G K P.right
  walk := contractWalk G K hT.isAcyclic hK P.walk
  simple := contractWalk_isPath G K hT.isAcyclic hK hT P.walk P.simple
  pendant := by
    intro c hc
    rcases contracted_vertex_cases G P K c with ⟨x,hx,he⟩ | ⟨v,hv,he⟩
    · exact (hc ((mem_contractWalk_support G K hT.isAcyclic hK P.walk c).mpr
        ⟨x,hx,he⟩)).elim
    · subst c
      refine ⟨componentOf G K (P.attachment G v),?_,?_,?_⟩
      · exact (mem_contractWalk_support G K hT.isAcyclic hK P.walk _).mpr
          ⟨P.attachment G v,P.attachment_mem G v,rfl⟩
      · exact (retained_pendant_adj_iff G P K hT.isAcyclic hK v hv _).mpr rfl
      · intro x hx
        exact (retained_pendant_adj_iff G P K hT.isAcyclic hK v hv x).mp hx

/-- The quotient spine contains exactly the old spine's actual components. -/
theorem mem_contractedSpine_support (c : Component G K) :
    c ∈ (contractedSpine G P K hT hK).walk.support ↔
      ∃ v ∈ P.walk.support, componentOf G K v = c :=
  mem_contractWalk_support G K hT.isAcyclic hK P.walk c

/-- Every off-spine vertex of the derived quotient spine has a unique original
retained pendant. This identifies the surviving arm set, not just its size. -/
theorem contracted_off_exists_unique (c : Component G K)
    (hc : c ∉ (contractedSpine G P K hT hK).walk.support) :
    ∃! v : P.Off, s(v.val,P.attachment G v) ∈ K ∧ componentOf G K v.val = c := by
  rcases contracted_vertex_cases G P K c with ⟨x,hx,he⟩ | ⟨v,hv,he⟩
  · exact (hc ((mem_contractedSpine_support G P K hT hK c).mpr ⟨x,hx,he⟩)).elim
  · refine ⟨v,⟨hv,he⟩,?_⟩
    intro w hw
    exact Subtype.ext (retained_pendant_singleton G P K v hv (hw.2.trans he.symm))

end ExactPath.ValleyPattern
