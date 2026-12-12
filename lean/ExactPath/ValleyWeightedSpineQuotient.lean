import ExactPath.ValleyWeightedSpineTransport
import ExactPath.DecoratedContractionPacket
import ExactPath.TreeBranchPatternQuotientLeaves

namespace ExactPath.ValleyPattern.WeightedSpine
open scoped BigOperators
open PacketContraction
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hG : G.IsTree) (hn : 0<P.walk.length)

noncomputable def central : {v : V // v≠actualRoot G P hG} :=
  actualEdges G P hG (.inl ⟨P.walk.length-1,by omega⟩)

 theorem central_parent : (actualEncoding G P hG).parent (central G P hG hn).val=
    actualRoot G P hG := by
  classical
  change coreIso G P hG
    (parent P.walk.length P.Off (P.attachmentIndex G hG)
      ((coreIso G P hG).symm ((coreIso G P hG) (.inl (⟨P.walk.length-1,by omega⟩ : Fin (P.walk.length+1))))))=
    coreIso G P hG (.inl (Fin.last P.walk.length))
  rw [(coreIso G P hG).symm_apply_apply]
  congr 1
  simp only [parent,dif_pos (show P.walk.length-1<P.walk.length by omega),Sum.inl.injEq]
  apply Fin.ext
  simp only [Fin.val_last]
  omega

@[simp] theorem actualEdges_eq_central (e : EdgeNames P.walk.length P.Off) :
    actualEdges G P hG e=central G P hG hn ↔
      e=.inl ⟨P.walk.length-1,by omega⟩ := (actualEdges G P hG).injective.eq_iff

noncomputable abbrev quotientLengths (k : {v : V // v≠actualRoot G P hG} → ℕ) :=
  quotientEdgeLengths (central G P hG hn) k

 theorem quotient_spine_length (k : {v : V // v≠actualRoot G P hG} → ℕ)
    (i : Fin P.walk.length) :
    spineLength G P hG (quotientLengths G P hG hn k) i=
      if i.val+1=P.walk.length then k (actualEdges G P hG (.inl i))-1
      else k (actualEdges G P hG (.inl i)) := by
  classical
  dsimp only [spineLength,quotientLengths,quotientEdgeLengths]
  rw [actualEdges_eq_central]
  have he : i= (⟨P.walk.length-1,by omega⟩ : Fin P.walk.length) ↔ i.val+1=P.walk.length := by
    rw [Fin.ext_iff]
    simp only [Fin.val_mk]
    omega
  simp only [Sum.inl.injEq,he]

@[simp] theorem quotient_arm_length (k : {v : V // v≠actualRoot G P hG} → ℕ)
    (a : P.Off) : armLength G P hG (quotientLengths G P hG hn k) a=
      k (actualEdges G P hG (.inr a)) := by
  classical
  dsimp only [armLength,quotientLengths,quotientEdgeLengths]
  rw [actualEdges_eq_central]
  simp

/-- The actual count-only quotient is a flat weighted spine. Exactly the
last spine edge loses one edge for central absorption; every side length is
its original group count. -/
noncomputable def quotientFlatIso (k : {v : V // v≠actualRoot G P hG} → ℕ)
    (hk : ∀e,2≤k e) :
    ((DecoratedContraction.layout (actualEncoding G P hG) (fun _=>0)
      (central G P hG hn) (central_parent G P hG hn)).quotient k) ≃g
      flatSpineGraph (∑i,spineLength G P hG (quotientLengths G P hG hn k) i) P.Off
        (fun a=>prefixAt (spineLength G P hG (quotientLengths G P hG hn k))
          (P.attachmentIndex G hG a))
        (armLength G P hG (quotientLengths G P hG hn k)) :=
  (rootedQuotientSubdivisionIso (actualEncoding G P hG) (fun _=>1) (fun _=>Nat.zero_lt_one)
    (central G P hG hn)
    (by simp [OrderedBranchPacketData.ofRooted,central_parent]) k hk).trans
    (actualFlatIso G P hG (quotientLengths G P hG hn k)
      (quotientEdgeLengths_positive _ k hk))

end ExactPath.ValleyPattern.WeightedSpine
