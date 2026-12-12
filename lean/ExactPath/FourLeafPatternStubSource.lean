import ExactPath.FourLeafPatternPreparedLift
import ExactPath.DecoratedStubMarks

/-! # Actual shifted ports at the prescribed original component marks -/
noncomputable section
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern Filter
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)]
  (P : Cut G D.majorCut) (central : P.Major) (hc : P.encoding.parent central.val=P.root)

def actualStubMark (c : Component G D.majorCut) : Fiber G D.majorCut c :=
  DecoratedStub.stubMark P.encoding central hc (Fiber G D.majorCut) P.parentPort P.childPort c

theorem actualStubMark_old (t : ℕ) (c : Component G D.majorCut) :
    DecoratedStub.stubMark P.encoding central hc (SeedVertex G D.majorCut (D.counts t))
      (fun e => Sum.inl (P.parentPort e)) (fun e => Sum.inl (P.childPort e)) c=
      Sum.inl (actualStubMark G S D P central hc c) :=
  DecoratedStub.stubMark_inl P.encoding central hc (Fiber G D.majorCut) P.parentPort P.childPort
    (fun c => Σ e : (componentGraph G D.majorCut c).edgeSet,Fin (D.counts t (seedEdge G D.majorCut c e))) c

def actualStubSource (q : Component G D.majorCut → ℕ) (t : ℕ) :=
  DecoratedContraction.graph P.encoding (PreparedVertex G S D q t)
    (fun c => pendantGraph (seedGraph G D.majorCut P.orientation (D.counts t) c)
      (DecoratedStub.stubMark P.encoding central hc (SeedVertex G D.majorCut (D.counts t))
        (fun e => Sum.inl (P.parentPort e)) (fun e => Sum.inl (P.childPort e)) c) (q c))
    (DecoratedStub.parentStubPort P.encoding central (SeedVertex G D.majorCut (D.counts t))
      (fun e => Sum.inl (P.parentPort e)) q)
    (DecoratedStub.childStubPort (SeedVertex G D.majorCut (D.counts t))
      (fun e => Sum.inl (P.childPort e)) q)
    (residualLength G S D P central q t)

set_option maxHeartbeats 1200000 in
theorem exists_eventually_actualStubSource (hG : G.IsTree)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4)
    (ih : ∀ (W : Type) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      Nat.card (Leaves (quotient H (originalCut H T)))≤4 →
      (alphaExceptions H (canonicalOrientation H) T).Finite) :
    ∃ q : Component G D.majorCut → ℕ,∀ᶠ t in atTop,
      Alpha (actualStubSource G S D P central hc q t) := by
  obtain ⟨q,hq⟩ := exists_eventually_prepared_lift G S D P central hc hG
    (actualStubMark G S D P central hc) hpattern ih
  refine ⟨q,hq.mono (fun t ht => ?_)⟩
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

end ExactPath.FourLeafPattern
