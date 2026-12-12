import ExactPath.DecoratedContractionPacket
import ExactPath.TreeBranchPatternQuotientLeaves

/-! # Balanced actual quotients for the chosen major-component rooting -/
noncomputable section
namespace ExactPath.FourLeafPattern
open TreeBranchPattern DecoratedContraction PacketContraction
attribute [local instance] Classical.propDecidable

/-- A nonempty actual rooted edge set contains a child of the root. The
central edge is obtained by following the terminating original parent chain. -/
theorem exists_root_child {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (v : I) (hv : v≠root) :
    ∃ c : {i : I // i≠root},E.parent c.val=root := by
  induction h : E.rank v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hp : E.parent v=root
    · exact ⟨⟨v,hv⟩,hp⟩
    · exact ih (E.rank (E.parent v)) (by simpa only [h] using E.parent_lt v hv)
        (E.parent v) hp rfl

/-- The packet quotient depends on the rooting and fixed piece counts only;
changing original major lengths does not change even the vertex names. -/
theorem layout_quotient_eq {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (l l' : {i : I // i≠root} → ℕ)
    (c : {i : I // i≠root}) (hc : E.parent c.val=root)
    (k : {i : I // i≠root} → ℕ) :
    (layout E l c hc).quotient k=(layout E l' c hc).quotient k := by
  apply SimpleGraph.ext
  funext x y
  dsimp only [layout,Skeleton.quotient,Skeleton.graph,centralSkeleton,packetData,
    OrderedBranchPacketData.ofRooted]
  split_ifs <;> rfl

noncomputable def layoutIso {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (l l' : {i : I // i≠root} → ℕ)
    (c : {i : I // i≠root}) (hc : E.parent c.val=root)
    (k : {i : I // i≠root} → ℕ) :
    (layout E l c hc).quotient k ≃g (layout E l' c hc).quotient k where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro x y
    change ((layout E l' c hc).quotient k).Adj x y ↔ ((layout E l c hc).quotient k).Adj x y
    rw [layout_quotient_eq E l l' c hc k]

/-- Transfer the one fixed labeling to any current connector lengths without
changing any quotient label, mark, group name, or depth coordinate. -/
noncomputable def layoutAlpha {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (l l' : {i : I // i≠root} → ℕ)
    (c : {i : I // i≠root}) (hc : E.parent c.val=root)
    (k : {i : I // i≠root} → ℕ) {h : ℕ}
    (g : AlphaLabeling ((layout E l c hc).quotient k) h) :
    AlphaLabeling ((layout E l' c hc).quotient k) h :=
  g.pullback (layoutIso E l' l c hc k)

@[simp] theorem layoutAlpha_depth {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (l l' : {i : I // i≠root} → ℕ)
    (c : {i : I // i≠root}) (hc : E.parent c.val=root)
    (k : {i : I // i≠root} → ℕ) {h : ℕ}
    (g : AlphaLabeling ((layout E l c hc).quotient k) h) :
    QuotientPacket.depth (layoutAlpha E l l' c hc k g).toGracefulLabeling=
      QuotientPacket.depth g.toGracefulLabeling := by
  ext x
  rfl

@[simp] theorem layoutAlpha_cut {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (l l' : {i : I // i≠root} → ℕ)
    (c : {i : I // i≠root}) (hc : E.parent c.val=root)
    (k : {i : I // i≠root} → ℕ) {h : ℕ}
    (g : AlphaLabeling ((layout E l c hc).quotient k) h) :
    (layoutAlpha E l l' c hc k g).cut=g.cut := rfl

/-- The classifier applies directly to any actual rooted encoding, including
the component cut's own encoding. No alternate-rooting isomorphism is assumed. -/
theorem rooted_layout_balanced_alpha {I : Type} [Fintype I]
    {Q : SimpleGraph I} {root : I} (E : RootedEdgeEncoding Q root)
    (length : {i : I // i≠root} → ℕ) (c : {i : I // i≠root})
    (hc : E.parent c.val=root) (hL : Nat.card (Leaves Q)≤4)
    (k : {i : I // i≠root} → ℕ) (hk : ∀ e,6≤k e) (heven : ∀ e,k e%2=0) :
    ∃ t,∃ A : AlphaLabeling ((layout E length c hc).quotient k) t,
      2*A.cut=t+1 ∧ A.cut=(t+1)/2 := by
  classical
  letI : Fintype (layout E length c hc).Group :=
    inferInstanceAs (Fintype {i : I // i≠root})
  have htree : ((layout E length c hc).quotient k).IsTree :=
    centralSkeleton_ofRooted_isTree E (fun e => length e+1)
      (fun e => Nat.succ_pos _) c ((packet_parent_none E length c).mpr hc) k
      (fun e => by have := hk e; omega)
  have hcard : Nat.card (Leaves ((layout E length c hc).quotient k))=
      Nat.card (Leaves Q) :=
    Nat.card_congr (rootedQuotientLeavesEquiv E (fun e => length e+1)
      (fun e => Nat.succ_pos _) c ((packet_parent_none E length c).mpr hc) k
      (fun e => by have := hk e; omega))
  exact (layout E length c hc).small_leaf_balanced_alpha k hk heven htree (hcard ▸ hL)

end ExactPath.FourLeafPattern
