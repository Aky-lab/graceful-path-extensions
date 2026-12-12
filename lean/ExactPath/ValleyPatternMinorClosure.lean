import ExactPath.ValleyPatternMinorOrder
import ExactPath.ValleyPatternNontrivialNormalize

/-! # Full valley-spine inheritance in nontrivial actual induced components -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (F : Set (Sym2 V)) (c : Component G F)
attribute [local instance] Classical.propDecidable
variable [Fintype (Fiber G F c)]

 theorem minor_degree_le_three (hdeg : ∀ x, G.degree x ≤ 3) (x : Fiber G F c) :
    (componentGraph G F c).degree x ≤ 3 := by
  simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,componentGraph] using
    (TreeBranchPattern.induced_degree_le G c.supp x).trans (hdeg x.val)

variable (P : Spine G) (hT : G.IsTree)
variable [Fintype (Component G (OrderedPattern.internalEdges G F c))]

/-- Every nontrivial actual minor component has a derived leaf-to-leaf,
subcubic valley spine with inherited edge lengths and both local guards.
No local spine, enumeration, isomorphism, or guard provider is supplied. -/
theorem exists_minor_valley_spine_uniform (hlen : 0 < P.walk.length)
    (hl : G.degree P.left = 1) (hr : G.degree P.right = 1)
    (hdeg : ∀ x, G.degree x ≤ 3)
    (edge : ∃ a b, (componentGraph G F c).Adj a b) :
    ∃ R : Spine (componentGraph G F c), ∃ hpos : 0 < R.walk.length,
      ∃ hleft : (componentGraph G F c).degree R.left = 1,
      ∃ hright : (componentGraph G F c).degree R.right = 1,
      ∀ weight : Sym2 V → ℝ, P.Guards G weight →
      RealValleyList ((canonicalArms G P hT hlen hl hr hdeg).map
        (fun v => weight s(v.val,P.attachment G v))) →
      R.Guards (componentGraph G F c) (fun e => weight (e.map Subtype.val)) ∧
      RealValleyList ((canonicalArms (componentGraph G F c) R
        (componentGraph_isTree G F hT.isAcyclic c) hpos hleft hright
        (minor_degree_le_three G F c hdeg)).map
          (fun v => weight s(v.val.val,(R.attachment (componentGraph G F c) v).val))) := by
  let H := componentGraph G F c
  let hH := componentGraph_isTree G F hT.isAcyclic c
  let Q := minorSpine G P F c hT
  let arms := canonicalArms G P hT hlen hl hr hdeg
  let localArms := minorArms G P F c hT arms
  obtain ⟨R,hleft,hright,hpos,_,hsub⟩ := exists_leaf_spine_of_edge H Q hH edge
  refine ⟨R,hpos,hleft,hright,?_⟩
  intro weight hg hv
  let localWeight := fun e : Sym2 (Fiber G F c) => weight (e.map Subtype.val)
  constructor
  · exact extended_weighted_guards H Q R hsub localWeight (minor_weighted_guards G P F c hT weight hg)
  · exact extended_canonical_valley H Q R hH hsub hpos hleft hright
      (minor_degree_le_three G F c hdeg) localArms
      (minorArms_complete G P F c hT arms (canonicalArms_complete G P hT hlen hl hr hdeg))
      (minorArms_ordered G P F c hT arms (canonicalArms_ordered G P hT hlen hl hr hdeg))
      localWeight (minorArms_valley G P F c hT arms weight hv)

end ExactPath.ValleyPattern
