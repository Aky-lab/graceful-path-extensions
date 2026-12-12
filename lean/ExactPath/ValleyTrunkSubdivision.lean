import ExactPath.ValleyTrunkIntervals
import ExactPath.ValleyWeightedSpineTransport

/-! Complete actual incoming-edge subdivision to prescribed-trunk bridge. -/
namespace ExactPath.ValleyPattern
open WeightedSpine
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

/-- The target's edge lengths are computed directly from the actual incoming
edge subdivision counts, preserving original spine order. -/
noncomputable def subdivisionTrunkLengths
    (len : {v : V // v≠actualRoot G P hT} → ℕ) (hp : ∀ e,0<len e)
    (hne : Nonempty P.Off) :=
  sourceTrunkLengths G P hT hlen hl hr hdeg
    (spineLength G P hT len) (fun _ => hp _)
    (armLength G P hT len) (fun _ => hp _) hne

/-- End-to-end graph identification: the actual source subdivision is the
prescribed trunk whose lengths are exact sums of its actual spine segments.
The input supplies neither a graph representation nor an isomorphism. -/
noncomputable def subdivisionTrunkIso
    (len : {v : V // v≠actualRoot G P hT} → ℕ) (hp : ∀ e,0<len e)
    (hne : Nonempty P.Off) :
    let D := subdivisionTrunkLengths G P hT hlen hl hr hdeg len hp hne
    (OrderedBranchPacketData.ofRooted (actualEncoding G P hT) len hp).graph ≃g
      (attachExterior (prescribedTrunk
        (plantJunction (initialExterior D.left D.leftPositive) D.firstSide) D.steps)
          D.right D.rightPositive).graph := by
  let L := spineLength G P hT len
  let S := armLength G P hT len
  have hsite : (fun a => prefixAt L (P.attachmentIndex G hT a)) = physicalArmSite G P hT L := by
    funext a
    exact (intervalLength_eq_prefixAt L (P.attachmentIndex G hT a)).symm
  let align : flatSpineGraph (∑i,L i) P.Off
      (fun a => prefixAt L (P.attachmentIndex G hT a)) S ≃g
      flatSpineGraph (intervalLength L 0 P.walk.length) P.Off
        (physicalArmSite G P hT L) S := by
    rw [intervalLength_eq_sum,hsite]
  exact (actualFlatIso G P hT len hp).trans
    (align.trans (sourceTrunkIso G P hT hlen hl hr hdeg L (fun _ => hp _) S (fun _ => hp _) hne))

/-- No side arms means the actual subdivision is precisely one physical
path, with no missing or padded vertices. -/
noncomputable def subdivisionNoArmsIso [IsEmpty P.Off]
    (len : {v : V // v≠actualRoot G P hT} → ℕ) (hp : ∀ e,0<len e) :
    (OrderedBranchPacketData.ofRooted (actualEncoding G P hT) len hp).graph ≃g
      SimpleGraph.pathGraph ((∑i,spineLength G P hT len i)+1) :=
  (actualFlatIso G P hT len hp).trans (noArmsFlatIso _ _ _ _)

end ExactPath.ValleyPattern
