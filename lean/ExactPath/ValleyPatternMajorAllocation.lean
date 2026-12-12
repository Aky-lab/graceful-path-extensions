import ExactPath.ValleyPatternMajorClass
import ExactPath.ValleyActualQuotientChoice
import ExactPath.ValleyFixedQuotientAllocation
import ExactPath.ComponentCutEncoding

namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentAbsorption ComponentSubdivision FourLeafPattern
  WeightedSpine DecoratedContraction MultiscaleAllocation
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)

 theorem majorRawWeight_positive (e : Sym2 (Component G D.majorCut))
    (he : e∈(quotient G D.majorCut).edgeSet) :
    0<quotientRawWeight G D.majorCut hG.isAcyclic D.majorCut_subset_edges
      (normalizedRawLimit G S D) e := by
  let f := (selectedEdgeEquiv G D.majorCut hG.isAcyclic D.majorCut_subset_edges).symm ⟨e,he⟩
  unfold quotientRawWeight
  rw [dif_pos he]
  change 0<normalizedRawLimit G S D f.val
  have hh := (mem_majorEdges G D.limit ⟨f.val,D.majorCut_subset_edges f.property⟩).mp f.property
  exact (normalizedRawLimit_edge G S D ⟨f.val,D.majorCut_subset_edges f.property⟩).symm ▸ hh

variable [Fintype (Component G D.majorCut)]

 theorem ofEncoding_majorLimit {r : Component G D.majorCut}
    (E : RootedEdgeEncoding (quotient G D.majorCut) r)
    (e : {v : Component G D.majorCut // v≠r}) :
    majorLimit G S D (Cut.ofEncoding G D.majorCut hG.isAcyclic D.majorCut_subset_edges r E) e =
    quotientRawWeight G D.majorCut hG.isAcyclic D.majorCut_subset_edges
      (normalizedRawLimit G S D) (E.edge e).val := by
  rw [quotientRawWeight,dif_pos (E.edge e).property]
  exact (normalizedRawLimit_edge G S D _).symm

/-- The exact major rooting and central edge are selected from the inherited
actual spine before the same approximants, quotient labeling, or seed sizes.
For every later seed-stub choice, the constructed quotient supplies its real
corrected allocation, with no additional geometry or labeling provider. -/
theorem exists_valley_actualAllocation (P : HostPattern G S)
    (ha : ∀i,CountsAdmissible G S hG P (D.counts i)) :
    ∃ C : Cut G D.majorCut,∃ c : C.Major,∃ hc : C.encoding.parent c.val=C.root,
      ∀q B,Nonempty (ActualAllocation G S D C c hc q B) := by
  classical
  let Q := quotient G D.majorCut
  let hQ := quotient_isTree G D.majorCut hG D.majorCut_subset_edges
  let R := majorPattern G S hG D P ha
  let w := quotientRawWeight G D.majorCut hG.isAcyclic D.majorCut_subset_edges
    (normalizedRawLimit G S D)
  have hadm : R.Admissible Q hQ w := by
    have hh := majorPattern_admissible G S hG D P ha
    have transfer (i j : Fintype (Component G D.majorCut)) :
        @LeafSpine.Admissible _ i Q (fun _ _=>Classical.propDecidable _) R hQ w →
        @LeafSpine.Admissible _ j Q (fun _ _=>Classical.propDecidable _) R hQ w := by
      cases Subsingleton.elim i j
      exact id
    exact transfer _ _ hh
  let root := actualRoot Q R.toSpine hQ
  let E := actualEncoding Q R.toSpine hQ
  let C := Cut.ofEncoding G D.majorCut hG.isAcyclic D.majorCut_subset_edges root E
  let c := central Q R.toSpine hQ R.positive
  have hc : C.encoding.parent c.val=C.root := central_parent Q R.toSpine hQ R.positive
  obtain ⟨K,hK,k,hk,_,hev,happ,_,n,F,hF⟩ :=
    exists_actual_valley_quotient Q R.toSpine hQ R.positive
      (R.left_degree Q) (R.right_degree Q) (R.degree_bound Q) w
      (majorRawWeight_positive G S hG D)
      hadm.2 hadm.1 (epsilon (Fintype.card C.Major)) (epsilon_pos _) 0 6
  refine ⟨C,c,hc,?_⟩
  intro q B
  apply actualAllocation_of_fixed_quotient G S D C c hc hG K hK k hk
    (fun e=>Nat.even_iff.mp (hev e)) _ F hF.1 q B
  intro e
  rw [ofEncoding_majorLimit G S hG D E e]
  exact happ e

end ExactPath.ValleyPattern
