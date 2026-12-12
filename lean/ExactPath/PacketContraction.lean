import ExactPath.PacketContractionRooted
import ExactPath.PacketContractionPorts
import ExactPath.PacketContractionTree

namespace ExactPath.PacketContraction

/-- Every contraction fiber is a connected literal path, not merely a vertex set. -/
theorem pieceFiber_isTree (S : Skeleton) (k : S.Group → ℕ)
    (w : ∀ e, Fin (k e) → ℕ) (hw : ∀ e i,0<w e i) (p : Σ e,Fin (k e)) :
    ((S.pieces k w hw).comap (Sigma.mk p)).IsTree := by
  have h : (S.pieces k w hw).comap (Sigma.mk p) = SimpleGraph.pathGraph (w p.1 p.2) := by
    ext x y
    exact S.pieces_same k w hw p x y
  rw [h]
  exact pathGraph_isTree _ (hw p.1 p.2)

/-- The original finite tree's fixed count-only quotient is itself a tree. -/
theorem treeQuotient_isTree {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (k : {v : V // v≠r} → ℕ) (hk : ∀ e,0<k e) :
    (treeQuotient G r s hG hrs k).IsTree :=
  centralSkeleton_ofRooted_isTree (treeEncoding G r hG) _ _ _ _ k hk

/-- The quotient order is exactly the sum of the chosen original-group piece counts. -/
theorem treeQuotient_order {V : Type} [Fintype V] [DecidableEq V]
    (r : V) (k : {v : V // v≠r} → ℕ) :
    Nat.card (Σ e, Fin (k e)) = ∑ e, k e := by
  rw [Nat.card_sigma]
  simp

/-- Ranked source edges exclude reciprocal group links, so actual ports are unique. -/
theorem centralSkeleton_asymmetric (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (rank : D.E → ℕ) (hpos : ∀ e,0<rank e)
    (hrank : ∀ e f,D.parent e=some f → rank f<rank e) :
    (centralSkeleton D c hc).ParentAsymmetric := by
  intro e f b d hp hq
  have h₁ := centralSkeleton_parent_rank D c hc rank hpos hrank e f b hp
  have h₂ := centralSkeleton_parent_rank D c hc rank hpos hrank f e d hq
  omega

theorem rootedSkeleton_asymmetric {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) (c : {v : V // v≠r})
    (hc : (OrderedBranchPacketData.ofRooted R length positive).parent c=none) :
    (centralSkeleton (OrderedBranchPacketData.ofRooted R length positive) c hc).ParentAsymmetric := by
  apply centralSkeleton_asymmetric (OrderedBranchPacketData.ofRooted R length positive) c hc
    (fun e => R.rank e.val)
  · intro e
    have := R.parent_lt e.val e.property
    omega
  · intro e f hp
    have h := R.parent_lt e.val e.property
    simp only [OrderedBranchPacketData.ofRooted] at hp
    split_ifs at hp with he
    have hv := congrArg (fun z : Option {v : V // v≠r} => z.map Subtype.val) hp
    simp only [Option.map_some,Option.some.injEq] at hv
    simpa only [hv] using h

/-- Exact graph identification with the standard quotient-packet construction.
Its Boolean endpoint ports are fixed using size-two pieces before widths or labels. -/
noncomputable def packetReassembleIso (D : OrderedBranchPacketData) (c : D.E)
    (hc : D.parent c=none) (k : D.E → ℕ) (w : ∀ e, Fin (k e) → ℕ)
    (ha : (centralSkeleton D c hc).ParentAsymmetric)
    (hw : ∀ e i, 0<w e i) (hsum : ∀ e, ∑ i, w e i=centralLengths D c e) :
    QuotientPacket.graph ((centralSkeleton D c hc).quotient k)
      (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _)
      (((centralSkeleton D c hc).boolPorts k).map
        (fun p => QuotientPacket.pathTip (w p.1 p.2) (hw p.1 p.2))) ≃g D.graph := by
  have h := reassembleIso D c hc k w hw hsum
  rw [(centralSkeleton D c hc).pieces_eq_boolPacketGraph k w ha hw] at h
  exact h


/-- End-to-end actual-tree packet identification. No representation, port,
asymmetry, original-vertex, or target-isomorphism provider is assumed. -/
noncomputable def treePacketIso {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (length : {v : V // v≠r} → ℕ) (positive : ∀ e,0<length e)
    (k : {v : V // v≠r} → ℕ) (w : ∀ e, Fin (k e) → ℕ)
    (hw : ∀ e i, 0<w e i)
    (hsum : ∀ e, ∑ i, w e i =
      centralLengths (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) length positive)
        ⟨s,(G.ne_of_adj hrs).symm⟩ e) :
    QuotientPacket.graph (treeQuotient G r s hG hrs k)
      (fun p => Fin (w p.1 p.2)) (fun _ => SimpleGraph.pathGraph _)
      (((treeSkeleton G r s hG hrs).boolPorts k).map
        (fun p => QuotientPacket.pathTip (w p.1 p.2) (hw p.1 p.2))) ≃g
      (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) length positive).graph := by
  have ha : (treeSkeleton G r s hG hrs).ParentAsymmetric :=
    rootedSkeleton_asymmetric (treeEncoding G r hG) _ _ _ _
  have h := treeReassembleIso G r s hG hrs length positive k w hw hsum
  rw [(treeSkeleton G r s hG hrs).pieces_eq_boolPacketGraph k w ha hw] at h
  exact h

end ExactPath.PacketContraction
