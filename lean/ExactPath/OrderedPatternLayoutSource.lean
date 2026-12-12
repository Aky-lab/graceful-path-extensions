import ExactPath.OrderedPatternLayoutOrders

namespace ExactPath.OrderedPattern
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace Data
variable {V : Type} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : Data G) (E : RootedEdgeEncoding G D.root)
    (length : {v : V // v≠D.root} → ℕ) (positive : ∀e,0<length e)

 theorem source_parent_order (e p : {v : V // v≠D.root})
    (hp : (OrderedBranchPacketData.ofRooted E length positive).parent e=some p) :
    D.rank (E.edge p)<D.rank (E.edge e) ∧ D.side (E.edge p)=D.side (E.edge e) := by
  have hpe := (packet_parent_iff E length positive e p).mp hp
  constructor
  · apply D.ancestor_before
    apply (strictAncestor_iff_packet E length positive p e).mpr
    refine ⟨?_,Relation.ReflTransGen.single hp⟩
    intro h
    subst p
    exact (OrderedBranchPacketData.ofRooted E length positive).parent_ne e hp
  · apply D.sides (E.edge p) (E.edge e) p.val
    · simp [RootedEdgeEncoding.edge]
    · simp [RootedEdgeEncoding.edge,hpe]
    · exact p.property

 theorem source_earlier_sum (w : G.edgeSet → ℕ) (e : {v : V // v≠D.root}) :
    (∑f∈(OrderedBranchPacketData.ofRooted E length positive).rankEarlier
      (D.rank ∘ E.edge) (D.side ∘ E.edge) e,w (E.edge f)) = ∑f∈D.earlier (E.edge e),w f := by
  classical
  apply Finset.sum_equiv E.edgeEquiv
  · intro f
    unfold OrderedBranchPacketData.rankEarlier earlier
    dsimp only [Function.comp_apply,OrderedBranchPacketData.ofRooted]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change (_ ∧ _ ∧ ¬ (OrderedBranchPacketData.ofRooted E length positive).Ancestor f e) ↔
      (_ ∧ _ ∧ ¬ StrictAncestor G D.root (E.edge f).val (E.edge e).val)
    constructor
    · rintro ⟨hs,hr,hn⟩
      change D.rank (E.edge f)<D.rank (E.edge e) at hr
      exact ⟨hs,hr,(packet_nonancestor_iff E length positive f e (fun h=>by subst f; omega)).mp hn⟩
    · rintro ⟨hs,hr,hn⟩
      change D.rank (E.edge f)<D.rank (E.edge e) at hr
      exact ⟨hs,hr,(packet_nonancestor_iff E length positive f e (fun h=>by subst f; omega)).mpr hn⟩
  · intro f _
    rfl

/-- Literal actual earlier-set inequalities construct all finite side orders
and an alpha-labeling of the original rooted source subdivision. -/
theorem source_balanced (w : G.edgeSet → ℕ) (hw : ∀e,0<w e)
    (hmargin : ∀e,(∑f∈D.earlier e,w f)<w e)
    (c : {v : V // v≠D.root}) (hmin : ∀e,D.rank (E.edge c)≤D.rank (E.edge e))
    (hcentral : length c=2*w (E.edge c)-1)
    (heven : ∀e,e≠c → length e=2*w (E.edge e)) :
    E.parent c.val=D.root ∧ ∃ n,∃ f : AlphaLabeling
      (OrderedBranchPacketData.ofRooted E length positive).graph n,2*f.cut=n+1 := by
  classical
  let F := OrderedBranchPacketData.ofRooted E length positive
  obtain ⟨hc,right,left,hn,hcover,hr,hl⟩ := F.rank_orders (D.rank ∘ E.edge)
    (D.rank_injective.comp E.edge_injective) (D.side ∘ E.edge) (w ∘ E.edge)
    (D.source_parent_order E length positive)
    (fun e=>by
      change (∑f∈(OrderedBranchPacketData.ofRooted E length positive).rankEarlier
        (D.rank ∘ E.edge) (D.side ∘ E.edge) e,w (E.edge f)) < w (E.edge e)
      rw [D.source_earlier_sum E length positive]; exact hmargin _)
    c hmin
  have hroot : E.parent c.val=D.root := by
    simpa [F,OrderedBranchPacketData.ofRooted] using hc
  obtain ⟨f,hf⟩ := F.source_balanced_alpha (w ∘ E.edge) (fun e=>hw _) c hc
    hcentral heven right left hn hcover hr hl
  refine ⟨hroot,_,f,?_⟩
  rw [hf]
  have := hw (E.edge c)
  dsimp only [Function.comp_apply]
  omega

end Data
end ExactPath.OrderedPattern
