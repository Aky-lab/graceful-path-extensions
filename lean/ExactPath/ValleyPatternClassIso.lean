import ExactPath.ValleyPatternClass

/-! # Source conditions transported through actual graph isomorphisms -/
namespace ExactPath.ValleyPattern
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
variable (P : LeafSpine G) (e : G ≃g H)

noncomputable def LeafSpine.mapIso : LeafSpine H where
  toSpine := P.toSpine.mapIso e
  positive := by simpa only [Spine.mapIso,SimpleGraph.Walk.length_map] using P.positive
  leftLeaf := (Nat.card_congr (e.mapNeighborSet P.left)).symm.trans P.leftLeaf
  rightLeaf := (Nat.card_congr (e.mapNeighborSet P.right)).symm.trans P.rightLeaf
  subcubic := by
    intro w
    obtain ⟨x,rfl⟩ := e.surjective w
    exact (Nat.card_congr (e.mapNeighborSet x)).symm.trans_le (P.subcubic x)

 theorem LeafSpine.mapIso_admissible (hG : G.IsTree) (hH : H.IsTree)
    (source : Sym2 V → ℝ) (target : Sym2 W → ℝ)
    (weights : ∀ x y, G.Adj x y → target s(e x,e y) = source s(x,y))
    (ha : P.Admissible G hG source) : (P.mapIso G H e).Admissible H hH target := by
  constructor
  · intro w z hwz
    obtain ⟨v,rfl⟩ := (P.toSpine.offEquiv G H e).surjective w
    obtain ⟨y,rfl⟩ := e.surjective z
    change H.Adj ((P.toSpine.mapIso e).attachment H (P.toSpine.mapOff G H e v)) (e y) at hwz
    rw [P.toSpine.mapOff_attachment G H e v] at hwz
    have hvy := e.map_rel_iff.mp hwz
    change target s(e v.val,(P.toSpine.mapIso e).attachment H (P.toSpine.mapOff G H e v)) ≤ target s((P.toSpine.mapIso e).attachment H (P.toSpine.mapOff G H e v),e y)
    rw [P.toSpine.mapOff_attachment G H e v,weights _ _ (P.toSpine.attachment_adj G v),weights _ _ hvy]
    exact ha.1 v y hvy
  · let arms := P.armList G hG
    have eq := canonicalArms_unique H (P.toSpine.mapIso e) hH
      (P.mapIso G H e).positive ((P.mapIso G H e).left_degree H)
      ((P.mapIso G H e).right_degree H) ((P.mapIso G H e).degree_bound H)
      (arms.map (P.toSpine.mapOff G H e))
      (mapOff_list_complete G H P.toSpine e arms
        (canonicalArms_complete G P.toSpine hG P.positive (P.left_degree G) (P.right_degree G) (P.degree_bound G)))
      (mapOff_list_ordered G H P.toSpine e hG hH arms
        (canonicalArms_ordered G P.toSpine hG P.positive (P.left_degree G) (P.right_degree G) (P.degree_bound G)))
    change RealValleyList (((P.mapIso G H e).armList H hH).map _)
    change RealValleyList ((canonicalArms H (P.toSpine.mapIso e) hH _ _ _ _).map _)
    rw [← eq]
    change RealValleyList ((arms.map (P.toSpine.mapOff G H e)).map (fun v => target s(v.val,(P.toSpine.mapIso e).attachment H v)))
    rw [mapOff_list_weights G H P.toSpine e arms source target weights]
    exact ha.2

end ExactPath.ValleyPattern
