import ExactPath.PacketContractionAssembly
import ExactPath.PacketContractionDegree

namespace ExactPath.PacketContraction

noncomputable instance rootedGroupFintype {V : Type} [Fintype V]
    {G : SimpleGraph V} {r : V} (R : RootedEdgeEncoding G r)
    (length : {v : V // v≠r} → ℕ) (positive : ∀ e,0<length e) :
    Fintype (OrderedBranchPacketData.ofRooted R length positive).E := by
  classical
  exact inferInstanceAs (Fintype {v : V // v≠r})

noncomputable instance centralGroupFintype (D : OrderedBranchPacketData) [Fintype D.E]
    (c : D.E) (hc : D.parent c=none) : Fintype (centralSkeleton D c hc).Group :=
  inferInstanceAs (Fintype D.E)

/-- An actual selected edge, oriented away from its first endpoint, is a valid
central group. No parent-edge identification is requested from the caller. -/
theorem rooted_central_parent {V : Type} {G : SimpleGraph V} {r s : V}
    (R : RootedEdgeEncoding G r) (hrs : G.Adj r s)
    (length : {v : V // v≠r} → ℕ) (positive : ∀ e,0<length e) :
    (OrderedBranchPacketData.ofRooted R length positive).parent
      ⟨s, (G.ne_of_adj hrs).symm⟩ = none := by
  have hp : R.parent s=r := by
    rcases (R.adj_iff r s).mp hrs with ⟨hn,_⟩ | ⟨_,hp⟩
    · exact (hn rfl).elim
    · exact hp
  simp [OrderedBranchPacketData.ofRooted,hp]

/-- The number of original groups is exactly the number of actual source edges. -/
theorem rooted_group_card {V : Type} [Fintype V] {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) :
    Nat.card {v : V // v≠r} = Nat.card G.edgeSet :=
  Nat.card_congr R.edgeEquiv

/-- Source-edge form of the uniform degree bound required by sparse corrections. -/
theorem rooted_quotient_degree {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r)
    (length : {v : V // v≠r} → ℕ) (positive : ∀ e,0<length e)
    (c : {v : V // v≠r})
    (hc : (OrderedBranchPacketData.ofRooted R length positive).parent c=none)
    (k : {v : V // v≠r} → ℕ)
    [DecidableRel ((centralSkeleton (OrderedBranchPacketData.ofRooted R length positive) c hc).graph k).Adj]
    (x : Σ e, Fin (k e)) :
    ((centralSkeleton (OrderedBranchPacketData.ofRooted R length positive) c hc).graph k).degree x ≤
      2 * Nat.card G.edgeSet := by
  classical
  have h := Skeleton.degree_le_twice_groups
    (centralSkeleton (OrderedBranchPacketData.ofRooted R length positive) c hc) k x
  rw [← Nat.card_eq_fintype_card] at h
  change _ ≤ 2 * Nat.card {v : V // v≠r} at h
  rw [rooted_group_card R] at h
  exact h

/-- Choose an encoding from the actual finite tree, rather than receiving one
as an additional geometric input. The selected actual edge is central. -/
noncomputable def treeEncoding {V : Type} [Fintype V] (G : SimpleGraph V)
    (r : V) (hG : G.IsTree) : RootedEdgeEncoding G r :=
  (exists_rootedEdgeEncoding G r hG).some

/-- Canonical source-group coordinates from a tree and a selected adjacent pair. -/
noncomputable def treeSkeleton {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s) : Skeleton :=
  centralSkeleton (OrderedBranchPacketData.ofRooted (treeEncoding G r hG)
    (fun _ => 1) (fun _ => Nat.zero_lt_one)) ⟨s,(G.ne_of_adj hrs).symm⟩
    (rooted_central_parent (treeEncoding G r hG) hrs _ _)

/-- The canonical quotient is selected from the original tree and piece counts
only. In particular neither path lengths nor any labeling is an input. -/
noncomputable def treeQuotient {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (k : {v : V // v≠r} → ℕ) : SimpleGraph (Σ e, Fin (k e)) :=
  (treeSkeleton G r s hG hrs).quotient k


/-- Exact actual-tree consequence: after the quotient has been fixed, every
positive piece-size assignment with central total `L+1` and other totals `L`
reconstructs the prescribed subdivision of that same tree. -/
noncomputable def treeReassembleIso {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (length : {v : V // v≠r} → ℕ) (positive : ∀ e,0<length e)
    (k : {v : V // v≠r} → ℕ) (w : ∀ e, Fin (k e) → ℕ)
    (hw : ∀ e i, 0<w e i)
    (hsum : ∀ e, ∑ i, w e i =
      centralLengths (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) length positive)
        ⟨s,(G.ne_of_adj hrs).symm⟩ e) :
    (treeSkeleton G r s hG hrs).pieces k w hw ≃g
      (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) length positive).graph := by
  let D := OrderedBranchPacketData.ofRooted (treeEncoding G r hG) length positive
  let c : {v : V // v≠r} := ⟨s,(G.ne_of_adj hrs).symm⟩
  have hc : D.parent c=none := rooted_central_parent (treeEncoding G r hG) hrs length positive
  have h := reassembleIso D c hc k w hw hsum
  have hg : (treeSkeleton G r s hG hrs).pieces k w hw =
      (centralSkeleton D c hc).pieces k w hw := by
    apply SimpleGraph.ext
    funext x y
    dsimp only [Skeleton.pieces, treeSkeleton, centralSkeleton, D, c,
      OrderedBranchPacketData.ofRooted]
    split_ifs <;> rfl
  exact hg.symm ▸ h

/-- All original actual-tree vertices remain embedded in the literal piece
expansion and are carried to the canonical original-vertex embedding. -/
noncomputable def treeRetainedVertices {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (length : {v : V // v≠r} → ℕ) (positive : ∀ e,0<length e)
    (k : {v : V // v≠r} → ℕ) (w : ∀ e, Fin (k e) → ℕ)
    (hw : ∀ e i, 0<w e i)
    (hsum : ∀ e, ∑ i, w e i =
      centralLengths (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) length positive)
        ⟨s,(G.ne_of_adj hrs).symm⟩ e) :
    V ↪ (treeSkeleton G r s hG hrs).PieceVertex k w :=
  (orderedBranchOriginalEmbedding (treeEncoding G r hG) length positive).trans
    (treeReassembleIso G r s hG hrs length positive k w hw hsum).symm.toEquiv.toEmbedding


@[simp] theorem treeReassemble_retained {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (length : {v : V // v≠r} → ℕ) (positive : ∀ e,0<length e)
    (k : {v : V // v≠r} → ℕ) (w : ∀ e, Fin (k e) → ℕ)
    (hw : ∀ e i, 0<w e i)
    (hsum : ∀ e, ∑ i, w e i =
      centralLengths (OrderedBranchPacketData.ofRooted (treeEncoding G r hG) length positive)
        ⟨s,(G.ne_of_adj hrs).symm⟩ e) (v : V) :
    treeReassembleIso G r s hG hrs length positive k w hw hsum
      (treeRetainedVertices G r s hG hrs length positive k w hw hsum v) =
      orderedBranchOriginalEmbedding (treeEncoding G r hG) length positive v :=
  (treeReassembleIso G r s hG hrs length positive k w hw hsum).apply_symm_apply _

/-- Two vertices per piece suffice to keep its two attachment endpoints distinct. -/
theorem piece_endpoints_distinct {n : ℕ} (hn : 2≤n) :
    pathFirst (by omega : 0<n) ≠ pathLast (by omega : 0<n) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [pathFirst,pathLast] at hv
  omega

end ExactPath.PacketContraction
