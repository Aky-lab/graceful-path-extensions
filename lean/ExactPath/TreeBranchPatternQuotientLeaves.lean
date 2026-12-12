import ExactPath.TreeBranchPatternSubdivisionLeaves
import ExactPath.TreeBranchPatternBalancedQuotient

/-! # The literal packet quotient preserves the original major-tree leaves -/
noncomputable section
namespace ExactPath.PacketContraction
attribute [local instance] Classical.propDecidable
open TreeBranchPattern

/-- Central absorption accounts for exactly one fewer physical edge. -/
noncomputable def quotientEdgeLengths {E : Type} (c : E) (k : E → ℕ) : E → ℕ :=
  fun e=>if e=c then k e-1 else k e

 theorem quotientEdgeLengths_positive {E : Type} (c : E) (k : E → ℕ) (hk : ∀ e,2≤k e) :
    ∀ e,0<quotientEdgeLengths c k e := by
  intro e
  have := hk e
  dsimp [quotientEdgeLengths]
  split_ifs <;> omega

/-- The count-only quotient is the actual rooted subdivision with lengths
`k c-1` on the central edge and `k e` on every other source edge. -/
noncomputable def rootedQuotientSubdivisionIso {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) (c : {v : V // v≠r})
    (hc : (OrderedBranchPacketData.ofRooted R length positive).parent c=none)
    (k : {v : V // v≠r} → ℕ) (hk : ∀ e,2≤k e) :
    (centralSkeleton (OrderedBranchPacketData.ofRooted R length positive) c hc).graph k ≃g
      (OrderedBranchPacketData.ofRooted R (quotientEdgeLengths c k)
        (quotientEdgeLengths_positive c k hk)).graph := by
  classical
  let D := OrderedBranchPacketData.ofRooted R (quotientEdgeLengths c k)
    (quotientEdgeLengths_positive c k hk)
  have hc' : D.parent c=none := hc
  have htotal : centralLengths D c=k := by
    funext e
    have := hk e
    change (if e=c then quotientEdgeLengths c k e+1 else quotientEdgeLengths c k e)=k e
    by_cases he : e=c
    · simpa only [quotientEdgeLengths,he,if_pos] using Nat.sub_add_cancel (by omega : 1≤k e)
    · simp [quotientEdgeLengths,he,D]
      intro hh
      exact (he hh).elim
  have hg : (centralSkeleton (OrderedBranchPacketData.ofRooted R length positive) c hc).graph k =
      (centralSkeleton D c hc').graph k := by
    apply SimpleGraph.ext
    funext x y
    dsimp only [Skeleton.graph,centralSkeleton,D,OrderedBranchPacketData.ofRooted]
    split_ifs <;> rfl
  rw [hg]
  exact ((centralSkeleton D c hc').lengthIso htotal.symm).trans (centralGraphIso D c hc')

/-- The correspondence is an actual equivalence of leaf vertices, not only a
cardinality inequality. -/
noncomputable def rootedQuotientLeavesEquiv {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e,0<length e) (c : {v : V // v≠r})
    (hc : (OrderedBranchPacketData.ofRooted R length positive).parent c=none)
    (k : {v : V // v≠r} → ℕ) (hk : ∀ e,2≤k e) :
    Leaves ((centralSkeleton (OrderedBranchPacketData.ofRooted R length positive) c hc).graph k) ≃
      Leaves G :=
  (isoLeaves _ (rootedQuotientSubdivisionIso R length positive c hc k hk)).trans
    (orderedBranchSubdivisionLeavesEquiv R (quotientEdgeLengths c k)
      (quotientEdgeLengths_positive c k hk))

noncomputable def treeQuotientLeavesEquiv {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (k : {v : V // v≠r} → ℕ) (hk : ∀ e,2≤k e) :
    Leaves (treeQuotient G r s hG hrs k) ≃ Leaves G :=
  rootedQuotientLeavesEquiv (treeEncoding G r hG) (fun _=>1) (fun _=>Nat.zero_lt_one)
    ⟨s,hrs.ne.symm⟩ (rooted_central_parent (treeEncoding G r hG) hrs _ _) k hk

 theorem treeQuotient_card_leaves {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s)
    (k : {v : V // v≠r} → ℕ) (hk : ∀ e,2≤k e) :
    Nat.card (Leaves (treeQuotient G r s hG hrs k)) = Nat.card (Leaves G) :=
  Nat.card_congr (treeQuotientLeavesEquiv G r s hG hrs k hk)

/-- End-to-end actual major-tree theorem: choose any original central edge and
even counts at least six. At most four original leaves guarantee the constructed
quotient has a midpoint alpha labeling, without any supplied topology provider. -/
theorem treeQuotient_small_leaf_balanced_alpha {V : Type} [Fintype V] (G : SimpleGraph V)
    (r s : V) (hG : G.IsTree) (hrs : G.Adj r s) (hL : Nat.card (Leaves G)≤4)
    (k : {v : V // v≠r} → ℕ) (hk : ∀ e,6≤k e) (heven : ∀ e,k e%2=0) :
    ∃ t, ∃ F : AlphaLabeling (treeQuotient G r s hG hrs k) t,
      2*F.cut=t+1 ∧ F.cut=(t+1)/2 := by
  classical
  letI : Fintype (treeSkeleton G r s hG hrs).Group :=
    inferInstanceAs (Fintype {v : V // v≠r})
  have hcard := treeQuotient_card_leaves G r s hG hrs k (fun e=>by have := hk e; omega)
  exact (treeSkeleton G r s hG hrs).small_leaf_balanced_alpha k hk heven
    (treeQuotient_isTree G r s hG hrs k (fun e=>by have := hk e; omega))
    (by change Nat.card (Leaves (treeQuotient G r s hG hrs k))≤4; omega)

end ExactPath.PacketContraction
