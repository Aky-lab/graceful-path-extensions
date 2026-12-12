import ExactPath.OrdinarySitesSeeds
import ExactPath.ComponentCutEncoding
import ExactPath.TreeBranchPatternSmallQuotientAssembly

/-! # An internally chosen actual major quotient with a graceful approximation -/
noncomputable section
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  FourLeafPattern TreeBranchPattern PacketContraction DecoratedContraction MultiscaleAllocation
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)]

include hG in
theorem major_site_count_le : Nat.card D.majorCut≤Nat.card S := by
  have hh := card_all_minor_add_major G D.majorCut (originalCut G S)
    D.majorCut_subset_sites (originalCut_subset G S) hG
  rw [originalCut_card] at hh
  omega

include hG in
/-- Topology and limiting ratios select the actual root and central edge.
The approximation counts and the graceful quotient retain that exact encoding.
This includes the six-star parity selection and never assumes a quotient label. -/
theorem exists_actual_graceful_quotient (hS : Nat.card S≤6) :
    ∃ P : Cut G D.majorCut,∃ central : P.Major,∃ hc : P.encoding.parent central.val=P.root,
      ∀ B : ℕ,∃ K : ℕ,B<K ∧ ∃ k : P.Major → ℕ,
        (∀ e,6≤k e) ∧ (∀ e,k e%2=0) ∧
        (∀ e,|(k e:ℝ)-(K:ℝ)*majorLimit G S D P e|<epsilon (Fintype.card P.Major)) ∧
        ∃ h,Nonempty (GracefulLabeling ((layout P.encoding (fun _ => 0) central hc).quotient k) h) := by
  classical
  let Q := majorTree G S D
  have hQ : Q.IsTree := majorTree_isTree G S hG D
  obtain ⟨r₀,s₀,hrs₀⟩ := majorTree_has_edge G S hG D
  letI : Nontrivial (Component G D.majorCut) := ⟨⟨r₀,s₀,hrs₀.ne⟩⟩
  have hedge : Q.edgeFinset.card≤6 := by
    rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card]
    change Nat.card (quotient G D.majorCut).edgeSet≤6
    rw [quotient_card_edges G D.majorCut hG.isAcyclic D.majorCut_subset_edges]
    exact (major_site_count_le G S hG D).trans hS
  obtain ⟨r,hroot⟩ := small_source_quotient_with_approximation Q hQ hedge
  let E := treeEncoding Q r hQ
  let P := Cut.ofEncoding G D.majorCut hG.isAcyclic D.majorCut_subset_edges r E
  obtain ⟨s,hrs,hcounts⟩ := hroot (majorLimit G S D P) (majorLimit_pos G S D P)
  let central : P.Major := ⟨s,hrs.ne.symm⟩
  have hc : P.encoding.parent central.val=P.root := by
    rcases (E.adj_iff r s).mp hrs with ⟨hn,_⟩ | ⟨_,hp⟩
    · exact (hn rfl).elim
    · exact hp
  refine ⟨P,central,hc,fun B => ?_⟩
  obtain ⟨K,hK,k,hk,heven,happrox,_,h,hg⟩ := hcounts B
  refine ⟨K,hK,k,hk,heven,happrox,h,?_⟩
  exact hg

end ExactPath.OrdinarySites
