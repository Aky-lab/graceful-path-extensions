import ExactPath.ComponentSubdivisionMinorSites
import ExactPath.ComponentQuotientRefinementGroups

/-! # Actual minor-component patterns as fine-quotient vertex groups -/
namespace ExactPath.ComponentMinorPattern
open ComponentSubdivision ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F K : Set (Sym2 V)) (hFK : F ⊆ K)
  (c : Component G F)

/-- The fine original component containing an actual coarse-component vertex. -/
def fineVertex (v : Fiber G F c) : CoarseFiber G F K hFK c :=
  ⟨componentOf G K v.val,v.property⟩

 theorem fineVertex_adj {x y : Fiber G F c}
    (hxy : (remainder (componentGraph G F c) (minorSites G F K c)).Adj x y) :
    fineVertex G F K hFK c x=fineVertex G F K hFK c y := by
  rw [SimpleGraph.deleteEdges_adj] at hxy
  apply Subtype.ext
  apply SimpleGraph.ConnectedComponent.sound
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.deleteEdges_adj]
  exact ⟨hxy.1,hxy.2⟩

 theorem fineVertex_walk {x y : Fiber G F c}
    (w : (remainder (componentGraph G F c) (minorSites G F K c)).Walk x y) :
    fineVertex G F K hFK c x=fineVertex G F K hFK c y := by
  induction w with
  | nil => rfl
  | cons h w ih => exact (fineVertex_adj G F K hFK c h).trans ih

/-- Local remaining components map to their actual fine component in the host. -/
def componentMap : Component (componentGraph G F c) (minorSites G F K c) →
    CoarseFiber G F K hFK c :=
  SimpleGraph.ConnectedComponent.lift (fineVertex G F K hFK c)
    (fun _ _ w _ => fineVertex_walk G F K hFK c w)

@[simp] theorem componentMap_mk (v : Fiber G F c) :
    componentMap G F K hFK c
      (componentOf (componentGraph G F c) (minorSites G F K c) v)=
        fineVertex G F K hFK c v := rfl

 theorem componentMap_surjective : Function.Surjective (componentMap G F K hFK c) := by
  intro d
  obtain ⟨v,hv⟩ := d.val.exists_rep
  have hvc : componentOf G F v=c := (congrArg (coarseMap G F K hFK) hv).trans d.property
  refine ⟨componentOf (componentGraph G F c) (minorSites G F K c) ⟨v,hvc⟩,?_⟩
  apply Subtype.ext
  exact hv

end ExactPath.ComponentMinorPattern
