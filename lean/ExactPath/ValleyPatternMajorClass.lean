import ExactPath.ValleyPatternLimitClass
import ExactPath.ValleyPatternQuotientClass

namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentAbsorption ComponentSubdivision Filter Topology
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : FourLeafPattern.NormalizedBad G S)

 theorem normalizedPatternLimit_selected {x y : V}
    (he : s(x,y)∈originalCut G S) :
    normalizedPatternLimit G S hG D
      s(componentOf G (originalCut G S) x,componentOf G (originalCut G S) y)=
      normalizedRawLimit G S D s(x,y) :=
  quotientRawWeight_selected G (originalCut G S) hG.isAcyclic (originalCut_subset G S) _ he

 theorem major_coarse_positive :
    coarseEdges G D.majorCut (originalCut G S)=
      positiveCut (quotient G (originalCut G S)) (normalizedPatternLimit G S hG D) := by
  ext e
  constructor
  · rintro ⟨a,⟨f,hf,hpos⟩,rfl⟩
    subst a
    refine ⟨coarseEdges_subset G D.majorCut (originalCut G S) D.majorCut_subset_sites
      hG.isAcyclic (originalCut_subset G S) ⟨f.val,⟨f,rfl,hpos⟩,rfl⟩,?_⟩
    obtain ⟨a,ha⟩ := f
    induction a using Sym2.inductionOn with
    | _ x y =>
      rw [Sym2.map_mk,normalizedPatternLimit_selected G S hG D
        (D.majorCut_subset_sites ⟨⟨s(x,y),ha⟩,rfl,hpos⟩),
        normalizedRawLimit_edge G S D ⟨s(x,y),ha⟩]
      exact hpos
  · rintro ⟨he,hpos⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨x,y,hxy,hsel,hx,hy⟩ :=
        (quotient_adj_iff_exists_original G (originalCut G S) hG.isAcyclic
          (originalCut_subset G S) u v).mp he
      rw [← hx,← hy,normalizedPatternLimit_selected G S hG D hsel,
        normalizedRawLimit_edge G S D ⟨s(x,y),hxy⟩] at hpos
      refine ⟨s(x,y),⟨⟨s(x,y),hxy⟩,rfl,hpos⟩,?_⟩
      simp only [Sym2.map_mk,hx,hy]

 theorem major_coarse_nonempty : (coarseEdges G D.majorCut (originalCut G S)).Nonempty := by
  obtain ⟨e,he⟩ := D.majorCut_nonempty
  exact ⟨e.map (componentOf G (originalCut G S)),e,he,rfl⟩

variable (P : HostPattern G S) (ha : ∀i,CountsAdmissible G S hG P (D.counts i))

include ha in
theorem major_coarse_guards
    (v : P.toSpine.Off)
    (hv : s(v.val,P.toSpine.attachment (quotient G (originalCut G S)) v)∈
      coarseEdges G D.majorCut (originalCut G S))
    (y : Component G (originalCut G S))
    (hy : (quotient G (originalCut G S)).Adj
      (P.toSpine.attachment (quotient G (originalCut G S)) v) y) :
    s(P.toSpine.attachment (quotient G (originalCut G S)) v,y)∈
      coarseEdges G D.majorCut (originalCut G S) := by
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  rw [major_coarse_positive G S hG D] at hv ⊢
  exact positiveCut_guards _ P.toSpine _
    (normalizedPatternLimit_admissible G S hG D P ha).1 v hv y hy

noncomputable def majorPattern : LeafSpine (quotient G D.majorCut) := by
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  letI : Fintype (Component G D.majorCut) := Fintype.ofFinite _
  letI : Fintype (Component (quotient G (originalCut G S))
    (coarseEdges G D.majorCut (originalCut G S))) := Fintype.ofFinite _
  exact P.refine G D.majorCut (originalCut G S) D.majorCut_subset_sites
    (originalCut_subset G S) hG (major_coarse_nonempty G S D)
    (major_coarse_guards G S hG D P ha)

 theorem majorPattern_admissible :
    letI : Fintype (Component G D.majorCut) := Fintype.ofFinite _
    (majorPattern G S hG D P ha).Admissible (quotient G D.majorCut)
      (quotient_isTree G D.majorCut hG D.majorCut_subset_edges)
      (quotientRawWeight G D.majorCut hG.isAcyclic D.majorCut_subset_edges
        (normalizedRawLimit G S D)) := by
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  letI : Fintype (Component G D.majorCut) := Fintype.ofFinite _
  letI : Fintype (Component (quotient G (originalCut G S))
    (coarseEdges G D.majorCut (originalCut G S))) := Fintype.ofFinite _
  exact P.refine_admissible G D.majorCut (originalCut G S) D.majorCut_subset_sites
    (originalCut_subset G S) hG (major_coarse_nonempty G S D)
    (major_coarse_guards G S hG D P ha) (normalizedRawLimit G S D)
    (normalizedPatternLimit_admissible G S hG D P ha)

end ExactPath.ValleyPattern
