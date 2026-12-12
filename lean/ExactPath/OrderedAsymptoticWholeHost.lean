import ExactPath.OrderedAsymptoticAllocation
import ExactPath.FourLeafPatternWholeHost

/-! # The ordered major/minor assembly returns to the literal original target -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption FourLeafPattern Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree)
  [Fintype (quotient G (originalCut G S)).edgeSet]
  (D : Data (quotient G (originalCut G S))) (eta : ℝ)
  (N : NormalizedBad G S)

/-- An actual all-divergent ordered exception sequence is impossible. Root,
major labels, original ports, minor labels, stubs, corrected allocations, and
the final whole-host source isomorphism are all constructed internally. -/
theorem ordered_normalizedBad_impossible (heta : 0<eta)
    (ih : SmallerOrdered G S eta) (hord : OrderedBad G S hG D N eta) : False := by
  classical
  letI : Fintype (Component G N.majorCut) := Fintype.ofFinite _
  let M := majorData G S hG D N
  let E := (exists_rootedEdgeEncoding (quotient G N.majorCut) M.root
    (quotient_isTree G N.majorCut hG N.majorCut_subset_edges)).some
  let P := orderedCut G S hG D N E
  letI : Nonempty P.Major := orderedCut_major_nonempty G S hG D N E
  obtain ⟨central,_,hcentral⟩ := Finset.exists_min_image Finset.univ
    (fun e : P.Major => M.rank (E.edge e)) Finset.univ_nonempty
  have hmin : ∀e,M.rank (E.edge central)≤M.rank (E.edge e) := fun e => hcentral e (Finset.mem_univ e)
  have hc : E.parent central.val=M.root := M.minimum_child_root E central hmin
  let mark := actualStubMark G S N P central hc
  obtain ⟨q,B,hq,_,ha⟩ := exists_ordered_stubbed_seeds G S hG D eta N (by linarith)
    ih hord P.orientation mark
  obtain ⟨A⟩ := exists_ordered_actualAllocation G S hG D eta N E central hmin hc heta hord q B
  have hlift := eventually_prepared_lift G S N P central hc hG mark q B hq ha A
  have hsource : ∀ᶠ t in atTop,Alpha (actualStubSource G S N P central hc q t) := by
    filter_upwards [hlift] with t ht
    have he : (fun c => pendantGraph (seedGraph G N.majorCut P.orientation (N.counts t) c)
      (DecoratedStub.stubMark P.encoding central hc (SeedVertex G N.majorCut (N.counts t))
        (fun e => Sum.inl (P.parentPort e)) (fun e => Sum.inl (P.childPort e)) c) (q c)) =
      preparedGraph G S N P.orientation (actualStubMark G S N P central hc) q t := by
      funext c
      rw [actualStubMark_old]
      rfl
    unfold actualStubSource
    rw [he]
    exact ht _ _
  obtain ⟨t,ht,hpos⟩ := (hsource.and (eventually_positive_residual G S N P central q)).exists
  exact (N.bad t).2 ((alpha_iso_iff (actualStubAssemblyIso G S N P central hc hG q t hpos)).mp ht)

end ExactPath.OrderedPattern
