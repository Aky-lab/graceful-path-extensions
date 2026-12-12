import ExactPath.PacketContractionCentral
import ExactPath.PacketContractionPieces

namespace ExactPath.PacketContraction

/-- Equality of prescribed group totals transports only finite coordinates. -/
def Skeleton.lengthIso (S : Skeleton) {a b : S.Group → ℕ} (h : a=b) :
    S.graph a ≃g S.graph b := by
  subst b
  exact SimpleGraph.Iso.refl

/-- Any positive consecutive piece sizes with the prescribed exact group totals
reassemble the actual simultaneous subdivision, retaining its named vertices.
The quotient shape depends on `k`, not on `w` or any graceful labeling. -/
noncomputable def reassembleIso (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀ e, Fin (k e) → ℕ)
    (hw : ∀ e i, 0<w e i) (hsum : ∀ e, ∑ i, w e i=centralLengths D c e) :
    (centralSkeleton D c hc).pieces k w hw ≃g D.graph :=
  (((centralSkeleton D c hc).flattenIso k w hw).trans
    ((centralSkeleton D c hc).lengthIso (funext hsum))).trans (centralGraphIso D c hc)

/-- The root and all original vertices are explicitly retained, without an
original-vertex provider or a target-isomorphism assumption. -/
noncomputable def retainedOriginalVertices (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀ e, Fin (k e) → ℕ)
    (hw : ∀ e i, 0<w e i) (hsum : ∀ e, ∑ i, w e i=centralLengths D c e) :
    Option D.E ↪ (centralSkeleton D c hc).PieceVertex k w :=
  D.originalVertex.trans (reassembleIso D c hc k w hw hsum).symm.toEquiv.toEmbedding

@[simp] theorem reassemble_original (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀ e, Fin (k e) → ℕ)
    (hw : ∀ e i, 0<w e i) (hsum : ∀ e, ∑ i, w e i=centralLengths D c e)
    (v : Option D.E) :
    reassembleIso D c hc k w hw hsum (retainedOriginalVertices D c hc k w hw hsum v) =
      D.originalVertex v :=
  (reassembleIso D c hc k w hw hsum).apply_symm_apply _

/-- Actual tree edge orientation and piece counts determine the quotient before
physical lengths, parity corrections, or labels are selected. -/
theorem rootedSkeleton_independent_of_lengths {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (a b : {v : V // v≠r} → ℕ)
    (ha : ∀ e,0<a e) (hb : ∀ e,0<b e) (c : {v : V // v≠r})
    (hca : (OrderedBranchPacketData.ofRooted R a ha).parent c=none)
    (hcb : (OrderedBranchPacketData.ofRooted R b hb).parent c=none) :
    centralSkeleton (OrderedBranchPacketData.ofRooted R a ha) c hca =
      centralSkeleton (OrderedBranchPacketData.ofRooted R b hb) c hcb := by
  unfold centralSkeleton OrderedBranchPacketData.ofRooted
  congr 1
  funext e
  dsimp only
  split_ifs <;> rfl

end ExactPath.PacketContraction
