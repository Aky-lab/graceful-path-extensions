import ExactPath.ValleyPatternMinorQuotientClass
import ExactPath.ValleyPatternAdmissibilityCongr

/-! # Actual seed count restrictions inherit the canonical source conditions -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentMinorPattern ComponentAbsorption
universe u
theorem admissible_change_fintype {W : Type u} (i j : Fintype W)
    (H : SimpleGraph W) [DecidableRel H.Adj] (P : LeafSpine H) (hH : H.IsTree)
    (weight : Sym2 W → ℝ) :
    @LeafSpine.Admissible W i H _ P hH weight → @LeafSpine.Admissible W j H _ P hH weight := by
  cases Subsingleton.elim i j
  exact id

/-- A cut equality changes only the names of the actual component types. -/
theorem pattern_from_equal_cut {W : Type u} [Finite W] (H : SimpleGraph W)
    (T : Set H.edgeSet) (hH : H.IsTree) (C : Set (Sym2 W)) (hC : C ⊆ H.edgeSet)
    (heq : C=originalCut H T) {I : Type u} (a : I → H.edgeSet → ℕ) (A : I → Prop)
    (hyp : ∃ R : LeafSpine (quotient H C), ∀ i,A i →
      @LeafSpine.Admissible _ (Fintype.ofFinite _) (quotient H C) (fun _ _ => Classical.propDecidable _) R
        (quotient_isTree H C hH hC)
        (quotientRawWeight H C hH.isAcyclic hC (physicalWeight H (a i)))) :
    ∃ R : HostPattern H T, ∀ i,A i → CountsAdmissible H T hH R (a i) := by
  subst C
  exact hyp

variable {V : Type u} [Fintype V] (G : SimpleGraph V) (F K : Set (Sym2 V))
  (hFK : F ⊆ K) (hK : K ⊆ G.edgeSet) (hT : G.IsTree) (c : Component G F)
attribute [local instance] Classical.propDecidable

 theorem minor_physical_quotient (k : G.edgeSet → ℕ) :
    quotientRawWeight (componentGraph G F c) (minorSites G F K c)
      (componentGraph_isTree G F hT.isAcyclic c).isAcyclic (minorSites_subset G F K hK c)
      (fun e => physicalWeight G k (e.map Subtype.val)) =
    quotientRawWeight (componentGraph G F c) (minorSites G F K c)
      (componentGraph_isTree G F hT.isAcyclic c).isAcyclic (minorSites_subset G F K hK c)
      (physicalWeight (componentGraph G F c) (fun e => k (seedEdge G F c e))) := by
  funext e
  unfold quotientRawWeight
  split_ifs with he
  · unfold quotientWeight
    let f := (selectedEdgeEquiv (componentGraph G F c) (minorSites G F K c)
      (componentGraph_isTree G F hT.isAcyclic c).isAcyclic (minorSites_subset G F K hK c)).symm ⟨e,he⟩
    let a : (componentGraph G F c).edgeSet := ⟨f.val,minorSites_subset G F K hK c f.property⟩
    change physicalWeight G k (seedEdge G F c a).val =
      physicalWeight (componentGraph G F c) (fun e => k (seedEdge G F c e)) a.val
    rw [physicalWeight_edge,physicalWeight_edge]
  · rfl

include hFK in
 theorem exists_minor_counts_pattern (P : LeafSpine (quotient G K))
    (hne : (actualSites G F K c).Nonempty) :
    ∃ R : HostPattern (componentGraph G F c) (actualSites G F K c),
      ∀ k : G.edgeSet → ℕ,
      P.Admissible (quotient G K) (quotient_isTree G K hT hK)
        (quotientRawWeight G K hT.isAcyclic hK (physicalWeight G k)) →
      CountsAdmissible (componentGraph G F c) (actualSites G F K c)
        (componentGraph_isTree G F hT.isAcyclic c) R (fun e => k (seedEdge G F c e)) := by
  have hn : (minorSites G F K c).Nonempty := by
    obtain ⟨e,he⟩ := hne
    exact ⟨e.val,he⟩
  obtain ⟨R,hR⟩ := exists_minor_quotient_pattern G F K hFK hK hT c P hn
  apply pattern_from_equal_cut (componentGraph G F c) (actualSites G F K c)
    (componentGraph_isTree G F hT.isAcyclic c) (minorSites G F K c)
    (minorSites_subset G F K hK c) (actualSites_cut G F K hK c).symm
    (fun (k : G.edgeSet → ℕ) e => k (seedEdge G F c e)) (fun k => P.Admissible (quotient G K) (quotient_isTree G K hT hK) (quotientRawWeight G K hT.isAcyclic hK (physicalWeight G k)))
  refine ⟨R,?_⟩
  intro k hk
  have hh := hR (physicalWeight G k) hk
  rw [minor_physical_quotient G F K hK hT c k] at hh
  exact admissible_change_fintype _ _ _ R _ _ hh

end ExactPath.ValleyPattern
