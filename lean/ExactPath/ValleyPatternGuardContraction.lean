import ExactPath.ValleyPatternSpineContraction

/-! # Retained guards prevent merging of pendant attachment sites -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)

/-- Every arm of the actual contracted spine attaches at the component of its
original attachment. -/
theorem contracted_attachment_eq
    (c : (contractedSpine G P K hT hK).Off) (v : P.Off)
    (hv : s(v.val,P.attachment G v) ∈ K) (he : componentOf G K v.val = c.val) :
    (contractedSpine G P K hT hK).attachment (quotient G K) c =
      componentOf G K (P.attachment G v) := by
  classical
  apply Eq.symm
  apply Spine.neighbor_eq_attachment
  rw [← he]
  exact (retained_pendant_adj_iff G P K hT.isAcyclic hK v hv _).mpr rfl

/-- If retained arms retain all guards at their junction, and original side
arms have distinct attachment vertices, the surviving actual side arms still
have distinct attachment vertices. -/
theorem contracted_attachment_injective
    (distinct : Function.Injective (P.attachment G))
    (guards : ∀ v : P.Off, s(v.val,P.attachment G v) ∈ K →
      ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K) :
    Function.Injective ((contractedSpine G P K hT hK).attachment (quotient G K)) := by
  classical
  intro c d hcd
  obtain ⟨v,hv,_⟩ := contracted_off_exists_unique G P K hT hK c.val c.property
  obtain ⟨w,hw,_⟩ := contracted_off_exists_unique G P K hT hK d.val d.property
  have he : componentOf G K (P.attachment G v) = componentOf G K (P.attachment G w) := by
    rw [← contracted_attachment_eq G P K hT hK c v hv.1 hv.2,
      ← contracted_attachment_eq G P K hT hK d w hw.1 hw.2]
    exact hcd
  have hvw : v = w := distinct (component_eq_at_retained_vertex G K (guards w hw.1) he)
  apply Subtype.ext
  exact hv.2.symm.trans ((congrArg (fun u : P.Off => componentOf G K u.val) hvw).trans hw.2)

/-- A source endpoint which is not a side-arm attachment remains free of
side-arm attachments. This applies to both ends of the original leaf spine. -/
theorem contracted_endpoint_not_attachment (x : V)
    (endpoint : ∀ v : P.Off, P.attachment G v ≠ x)
    (guards : ∀ v : P.Off, s(v.val,P.attachment G v) ∈ K →
      ∀ y, G.Adj (P.attachment G v) y → s(P.attachment G v,y) ∈ K)
    (c : (contractedSpine G P K hT hK).Off) :
    (contractedSpine G P K hT hK).attachment (quotient G K) c ≠ componentOf G K x := by
  classical
  intro he
  obtain ⟨v,hv,_⟩ := contracted_off_exists_unique G P K hT hK c.val c.property
  rw [contracted_attachment_eq G P K hT hK c v hv.1 hv.2] at he
  exact endpoint v (component_eq_at_retained_vertex G K (guards v hv.1) he.symm).symm

end ExactPath.ValleyPattern
