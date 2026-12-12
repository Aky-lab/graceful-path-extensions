import ExactPath.OrdinarySitesAllocation

/-! # Actual ordinary graceful lifting for prepared component seeds -/
noncomputable section
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  FourLeafPattern TreeBranchPattern DecoratedContraction Filter
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)]
  (P : Cut G D.majorCut) (central : P.Major) (hc : P.encoding.parent central.val=P.root)

set_option maxHeartbeats 1600000 in
theorem eventually_prepared_graceful (hG : G.IsTree)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (q : Component G D.majorCut → ℕ) (B : ℕ) (hq : ∀ c,q c≤B)
    (ha : ∀ᶠ t in atTop,∀ c,Alpha (preparedGraph G S D P.orientation mark q t c))
    (A : GracefulAllocation G S D P central hc q B) :
    ∀ᶠ t in atTop,
      ∀ (parentPort : ∀ e : P.Major,PreparedVertex G S D q t (P.encoding.parent e.val))
        (childPort : ∀ e : P.Major,PreparedVertex G S D q t e.val),
      Graceful (DecoratedContraction.graph P.encoding (PreparedVertex G S D q t)
        (preparedGraph G S D P.orientation mark q t) parentPort childPort
        (residualLength G S D P central q t)) := by
  classical
  filter_upwards [ha,eventually_positive_residual G S D P central q,A.corrected]
    with t ht hpos halloc
  intro parentPort childPort
  obtain ⟨H,p,delta,⟨R⟩,hp,hpar,hw⟩ := halloc
  let a := fun c => (preparedGraph_labeling G S D P.orientation mark q t c (ht c)).some
  let g := A.labeling.pullback (layoutIso P.encoding (residualLength G S D P central q t)
    (fun _ => 0) central hc A.counts)
  have hd : QuotientPacket.depth g=QuotientPacket.depth A.labeling := by ext x; rfl
  have hn : DecoratedSparse.allocationName P.encoding (residualLength G S D P central q t)
      central hc A.counts g=
      DecoratedSparse.allocationName P.encoding (fun _ => 0) central hc A.counts A.labeling :=
    congrArg (ComparableContraction.depthName DecoratedSparse.groupIndex A.counts) hd
  have RR : CorrectedComparableBaseline
      (DecoratedSparse.allocationName P.encoding (residualLength G S D P central q t)
        central hc A.counts g) H p
      (DecoratedSparse.namedGroupSize (residualLength G S D P central q t) central
        (preparedOrder G S D q t)) delta := by
    rw [hn,prepared_named_total G S D P central hG q t hpos]
    exact R
  apply DecoratedSparse.corrected_decorated_graceful P.encoding
    (residualLength G S D P central q t) hpos central hc A.counts
    (fun e => by have := A.minimum e; omega) (PreparedVertex G S D q t)
    (preparedGraph G S D P.orientation mark q t) (preparedOrder G S D q t) a
    (fun c => (preparedGraph_isTree G S hG D P.orientation mark q t c).connected)
    parentPort childPort g RR hp _ (preparedBound G S D B t)
    (preparedBound_two G S D B t) (preparedOrder_le G S hG D q B hq t) hw
  intro c
  rw [hd]
  exact hpar c

theorem eventually_actualStubSource_graceful (hG : G.IsTree)
    (q : Component G D.majorCut → ℕ) (B : ℕ) (hq : ∀ c,q c≤B)
    (ha : ∀ᶠ t in atTop,∀ c,
      Alpha (preparedGraph G S D P.orientation (actualStubMark G S D P central hc) q t c))
    (A : GracefulAllocation G S D P central hc q B) :
    ∀ᶠ t in atTop,Graceful (actualStubSource G S D P central hc q t) := by
  filter_upwards [eventually_prepared_graceful G S D P central hc hG
    (actualStubMark G S D P central hc) q B hq ha A] with t ht
  have he : (fun c => pendantGraph (seedGraph G D.majorCut P.orientation (D.counts t) c)
      (DecoratedStub.stubMark P.encoding central hc (SeedVertex G D.majorCut (D.counts t))
        (fun e => Sum.inl (P.parentPort e)) (fun e => Sum.inl (P.childPort e)) c) (q c))=
      preparedGraph G S D P.orientation (actualStubMark G S D P central hc) q t := by
    funext c
    rw [actualStubMark_old]
    rfl
  unfold actualStubSource
  rw [he]
  exact ht _ _

include D in
/-- The multi-major branch is now an actual graph theorem: the completed
four-site alpha result supplies all varying minor seeds, while the chosen
small-source graceful quotient and exact sparse allocation reassemble the host. -/
theorem eventually_graceful_of_four_site_minors (hG : G.IsTree) (hS : Nat.card S≤6)
    (hminor : ∀ c,Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4) :
    ∀ᶠ t in atTop,Graceful (graph G (canonicalOrientation G) (D.counts t)) := by
  obtain ⟨P,central,hc,hcounts⟩ := exists_actual_graceful_quotient G S hG D hS
  obtain ⟨q,B,hq,ha⟩ := exists_four_site_prepared_seeds G S hG D P.orientation
    (actualStubMark G S D P central hc) hminor
  obtain ⟨K,hK,k,hk,_,happrox,h,⟨g⟩⟩ := hcounts 0
  obtain ⟨A⟩ := allocation_of_fixed_quotient G S D P central hc hG K hK k hk happrox g q B
  filter_upwards [eventually_actualStubSource_graceful G S D P central hc hG q B hq ha A,
    eventually_positive_residual G S D P central q] with t ht hpos
  exact (graceful_iso_iff (actualStubAssemblyIso G S D P central hc hG q t hpos)).mp ht

end ExactPath.OrdinarySites
