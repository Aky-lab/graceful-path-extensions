import ExactPath.FourLeafPatternLengthTransport
import ExactPath.DecoratedStubAbsorption

/-! # Exact return from the prepared major decomposition to the original host -/
noncomputable section
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern Filter
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)]
  (P : Cut G D.majorCut) (central : P.Major) (hc : P.encoding.parent central.val=P.root)

theorem stub_total_eq (q : Component G D.majorCut → ℕ) (t : ℕ)
    (hpos : ∀ e,0<residualLength G S D P central q t e) :
    DecoratedStub.total central q (residualLength G S D P central q t)=
      P.MajorLength D.majorCut_subset_edges (D.counts t) := by
  funext e
  have hp := hpos e
  change 0<majorCount G S D P t e-q e.val-(if e=central then q P.root else 0) at hp
  change (if e=central then q P.root else 0)+
    (majorCount G S D P t e-q e.val-(if e=central then q P.root else 0))+q e.val=
      majorCount G S D P t e
  omega

/-- The actual prepared source is the literal full subdivision, including all
original vertices and every prescribed major/minor interior. -/
noncomputable def actualStubAssemblyIso (hG : G.IsTree)
    (q : Component G D.majorCut → ℕ) (t : ℕ)
    (hpos : ∀ e,0<residualLength G S D P central q t e) :
    actualStubSource G S D P central hc q t ≃g
      graph G (canonicalOrientation G) (D.counts t) :=
  ((DecoratedStub.absorptionIso P.encoding central hc
    (SeedVertex G D.majorCut (D.counts t))
    (seedGraph G D.majorCut P.orientation (D.counts t))
    (fun e => Sum.inl (P.parentPort e)) (fun e => Sum.inl (P.childPort e))
    q (residualLength G S D P central q t) hpos).trans
    (decoratedCountIso P.encoding (SeedVertex G D.majorCut (D.counts t))
      (seedGraph G D.majorCut P.orientation (D.counts t))
      (fun e => Sum.inl (P.parentPort e)) (fun e => Sum.inl (P.childPort e))
      _ _ (stub_total_eq G S D P central q t hpos))).trans
    (P.canonicalAssemblyIso hG.isAcyclic D.majorCut_subset_edges (D.counts t))

@[simp] theorem actualStubAssemblyIso_old (hG : G.IsTree)
    (q : Component G D.majorCut → ℕ) (t : ℕ)
    (hpos : ∀ e,0<residualLength G S D P central q t e)
    (c : Component G D.majorCut) (v : Fiber G D.majorCut c) :
    actualStubAssemblyIso G S D P central hc hG q t hpos (.inl ⟨c,.inl (.inl v)⟩)=
      .inl v.val := by
  exact congrArg (P.canonicalAssemblyIso hG.isAcyclic D.majorCut_subset_edges (D.counts t))
    (decoratedCountIso_old P.encoding (SeedVertex G D.majorCut (D.counts t))
      (seedGraph G D.majorCut P.orientation (D.counts t))
      (fun e => Sum.inl (P.parentPort e)) (fun e => Sum.inl (P.childPort e))
      _ _ (stub_total_eq G S D P central q t hpos) c (.inl v))

include D in
theorem normalizedBad_impossible (hG : G.IsTree)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4)
    (ih : ∀ (W : Type) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      Nat.card (Leaves (quotient H (originalCut H T)))≤4 →
      (alphaExceptions H (canonicalOrientation H) T).Finite) : False := by
  let P := Cut.ofTree G D.majorCut hG D.majorCut_subset_edges
  obtain ⟨e,he⟩ := D.majorCut_nonempty
  let e' := P.majorEquiv.symm ⟨e,he⟩
  obtain ⟨central,hc⟩ := exists_root_child P.encoding e'.val e'.property
  obtain ⟨q,hq⟩ := exists_eventually_actualStubSource G S D P central hc hG hpattern ih
  obtain ⟨t,ht,hpos⟩ := (hq.and (eventually_positive_residual G S D P central q)).exists
  exact (D.bad t).2 ((alpha_iso_iff (actualStubAssemblyIso G S D P central hc hG q t hpos)).mp ht)

end ExactPath.FourLeafPattern
