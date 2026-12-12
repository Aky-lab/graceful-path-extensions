import ExactPath.ValleyPatternSpineContraction
import ExactPath.OrderedPatternComponentRoot

/-! # Actual induced minor components retain a caterpillar spine

Contracting all edges outside the chosen component and using the proved
identity-preserving component isomorphism gives the spine inside that component.
The ends may need extension by one pendant before imposing leaf endpoints.
-/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u v

/-- Transport a supplied source path through an independently proved graph
isomorphism. This is an internal transport lemma, not an isomorphism hypothesis
in the component theorem below. -/
noncomputable def Spine.mapIso {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (P : Spine G) (e : G ≃g H) : Spine H where
  left := e P.left
  right := e P.right
  walk := P.walk.map e.toHom
  simple := SimpleGraph.Walk.map_isPath_of_injective e.injective P.simple
  pendant := by
    intro y hy
    have hn : e.symm y ∉ P.walk.support := by
      intro hm
      apply hy
      rw [SimpleGraph.Walk.support_map,List.mem_map]
      exact ⟨e.symm y,hm,e.apply_symm_apply y⟩
    obtain ⟨x,hx,ha,hu⟩ := P.pendant (e.symm y) hn
    refine ⟨e x,?_,?_,?_⟩
    · rw [SimpleGraph.Walk.support_map,List.mem_map]
      exact ⟨x,hx,rfl⟩
    · simpa using e.map_rel_iff.mpr ha
    · intro z hz
      have he : e.symm z = x := hu _ (by simpa using e.symm.map_rel_iff.mpr hz)
      simpa using congrArg e he

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (F : Set (Sym2 V)) (c : Component G F) (hT : G.IsTree)

/-- A concrete spine in the original induced component, obtained without
supplying any local path, graph representation, or attachment data. -/
noncomputable def minorSpine : Spine (componentGraph G F c) :=
  (contractedSpine G P (OrderedPattern.internalEdges G F c) hT
    (OrderedPattern.internalEdges_subset G F c)).mapIso
      (OrderedPattern.internalQuotientIso G F c hT).symm

include hT in
/-- Each induced minor component is an actual tree. -/
theorem minorSpine_isTree : (componentGraph G F c).IsTree :=
  componentGraph_isTree G F hT.isAcyclic c

end ExactPath.ValleyPattern
