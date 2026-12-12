import ExactPath.ValleyTrunkSubdivision
import ExactPath.ValleyWeightedSpineQuotient

namespace ExactPath.ValleyPattern
open WeightedSpine PacketContraction
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree) (hlen : 0 < P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1) (hdeg : ∀ x, G.degree x≤3)

noncomputable def quotientTrunkLengths
    (k : {v : V // v≠actualRoot G P hT} → ℕ) (hk : ∀ e,2≤k e)
    (hne : Nonempty P.Off) :=
  subdivisionTrunkLengths G P hT hlen hl hr hdeg (quotientLengths G P hT hlen k)
    (quotientEdgeLengths_positive _ k hk) hne

/-- The literal count-only quotient, with central absorption at the original
rightmost edge, is exactly the prescribed physical trunk. -/
noncomputable def quotientTrunkIso
    (k : {v : V // v≠actualRoot G P hT} → ℕ) (hk : ∀ e,2≤k e)
    (hne : Nonempty P.Off) :
    let D := quotientTrunkLengths G P hT hlen hl hr hdeg k hk hne
    ((DecoratedContraction.layout (actualEncoding G P hT) (fun _=>0)
      (central G P hT hlen) (central_parent G P hT hlen)).quotient k) ≃g
      (attachExterior (prescribedTrunk
        (plantJunction (initialExterior D.left D.leftPositive) D.firstSide) D.steps)
          D.right D.rightPositive).graph :=
  (rootedQuotientSubdivisionIso (actualEncoding G P hT) (fun _=>1) (fun _=>Nat.zero_lt_one)
    (central G P hT hlen)
    (by simp [OrderedBranchPacketData.ofRooted,central_parent]) k hk).trans
      (subdivisionTrunkIso G P hT hlen hl hr hdeg (quotientLengths G P hT hlen k)
        (quotientEdgeLengths_positive _ k hk) hne)

/-- Even group counts give exactly the required physical parity: every side,
internal trunk link and left exterior is even; only the right exterior is odd. -/
theorem quotientTrunkLengths_parity
    (k : {v : V // v≠actualRoot G P hT} → ℕ) (hk : ∀ e,2≤k e)
    (hne : Nonempty P.Off) (heven : ∀ e,k e%2=0) :
    let D := quotientTrunkLengths G P hT hlen hl hr hdeg k hk hne
    D.left%2=0 ∧ D.firstSide%2=0 ∧ D.right%2=1 ∧
      ∀ s∈D.steps, s.trunkLength%2=0 ∧ s.sideLength%2=0 := by
  apply sourceTrunkLengths_parity G P hT hlen hl hr hdeg
    (spineLength G P hT (quotientLengths G P hT hlen k))
    (fun _ => quotientEdgeLengths_positive _ k hk _)
    (armLength G P hT (quotientLengths G P hT hlen k))
    (fun _ => quotientEdgeLengths_positive _ k hk _) hne
  · intro e he
    rw [quotient_spine_length,if_neg (by omega)]
    exact heven _
  · rw [quotient_spine_length,if_pos (by dsimp; omega)]
    have hh := hk (actualEdges G P hT (.inl ⟨P.walk.length-1,by omega⟩))
    have he := heven (actualEdges G P hT (.inl ⟨P.walk.length-1,by omega⟩))
    dsimp
    omega
  · intro a
    rw [quotient_arm_length]
    exact heven _

/-- The zero-arm count quotient is an actual path. -/
noncomputable def quotientNoArmsIso [IsEmpty P.Off]
    (k : {v : V // v≠actualRoot G P hT} → ℕ) (hk : ∀ e,2≤k e) :
    ((DecoratedContraction.layout (actualEncoding G P hT) (fun _=>0)
      (central G P hT hlen) (central_parent G P hT hlen)).quotient k) ≃g
      SimpleGraph.pathGraph ((∑i,spineLength G P hT (quotientLengths G P hT hlen k) i)+1) :=
  (quotientFlatIso G P hT hlen k hk).trans (noArmsFlatIso _ _ _ _)

end ExactPath.ValleyPattern
