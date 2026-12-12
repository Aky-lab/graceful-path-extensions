import ExactPath.OrderedPatternMinorInequalities
import ExactPath.RootedEdgeEncoding

/-! # Edge-deletion ancestry equals the actual incoming-parent ancestry -/
namespace ExactPath.OrderedPattern
open ComponentQuotient
universe u
variable {V : Type u} {G : SimpleGraph V} {r : V} (E : RootedEdgeEncoding G r)

 theorem rooted_ancestor_parent {a v : V} (hne : a ≠ v) :
    E.Ancestor a v ↔ v ≠ r ∧ E.Ancestor a (E.parent v) := by
  constructor
  · intro h
    rcases h.cases_tail with h | ⟨p,hp,hs⟩
    · exact (hne h.symm).elim
    · obtain ⟨hv,hpv⟩ := hs
      exact ⟨hv,hpv ▸ hp⟩
  · rintro ⟨hv,h⟩
    exact h.tail ⟨hv,rfl⟩

 theorem nonroot_not_ancestor_root (a : {v : V // v ≠ r}) : ¬ E.Ancestor a.val r := by
  intro h
  have hr := E.ancestor_rank_le h
  rw [E.root_rank] at hr
  exact a.property (E.rank_injective (by rw [E.root_rank]; omega))

 theorem deleted_adj_ancestor_iff (a : {v : V // v ≠ r}) {x y : V}
    (hxy : (G.deleteEdges {(E.edge a).val}).Adj x y) :
    E.Ancestor a.val x ↔ E.Ancestor a.val y := by
  rw [SimpleGraph.deleteEdges_adj] at hxy
  have forward {v w : V} (hv : v ≠ r) (hp : E.parent v=w)
      (hne : s(v,w) ≠ (E.edge a).val) : E.Ancestor a.val v ↔ E.Ancestor a.val w := by
    have hav : a.val ≠ v := by
      intro h
      apply hne
      change s(v,w)=s(E.parent a.val,a.val)
      rw [← hp,h]
      exact Sym2.eq_swap
    rw [rooted_ancestor_parent E hav]
    rw [hp]
    exact and_iff_right hv
  rcases (E.adj_iff x y).mp hxy.1 with ⟨hx,hp⟩ | ⟨hy,hp⟩
  · exact forward hx hp (by simpa only [Set.mem_singleton_iff] using hxy.2)
  · exact (forward hy hp (by
      simpa only [Set.mem_singleton_iff,Sym2.eq_swap] using hxy.2)).symm

 theorem deleted_walk_ancestor_iff (a : {v : V // v ≠ r}) {x y : V}
    (w : (G.deleteEdges {(E.edge a).val}).Walk x y) :
    E.Ancestor a.val x ↔ E.Ancestor a.val y := by
  induction w with
  | nil => exact Iff.rfl
  | cons h w ih => exact (deleted_adj_ancestor_iff E a h).trans ih

/-- The two components after deleting an incoming edge are exactly its rooted
parent subtree and its complement. No tree-path oracle is assumed. -/
theorem deleted_reachable_iff_not_ancestor (a : {v : V // v ≠ r}) (v : V) :
    (G.deleteEdges {(E.edge a).val}).Reachable r v ↔ ¬ E.Ancestor a.val v := by
  constructor
  · rintro ⟨w⟩ h
    exact nonroot_not_ancestor_root E a ((deleted_walk_ancestor_iff E a w).mpr h)
  · intro h
    suffices ∀ n v, E.rank v=n → ¬ E.Ancestor a.val v →
        (G.deleteEdges {(E.edge a).val}).Reachable r v from this _ v rfl h
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hnot
      by_cases hvr : v=r
      · subst v; exact .refl _
      · have hp : ¬ E.Ancestor a.val (E.parent v) := fun h => hnot (h.tail ⟨hvr,rfl⟩)
        have hw := ih (E.rank (E.parent v)) (hv ▸ E.parent_lt v hvr) _ rfl hp
        apply hw.trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨E.parent_adj hvr,?_⟩
        intro he
        have he' : E.edge ⟨v,hvr⟩ = E.edge a := Subtype.ext (Set.mem_singleton_iff.mp he)
        have hval := congrArg Subtype.val (E.edge_injective he')
        exact hnot (hval ▸ Relation.ReflTransGen.refl)

/-- Strict edge ancestry is exactly nonreflexive ancestry of the named child
vertices in the actual incoming-parent encoding. -/
theorem strictAncestor_iff_rooted_ancestor (a b : {v : V // v ≠ r}) :
    StrictAncestor G r (E.edge a).val (E.edge b).val ↔
      a ≠ b ∧ E.Ancestor a.val b.val := by
  have hne : (E.edge a).val ≠ (E.edge b).val ↔ a ≠ b := by
    constructor
    · intro h hab; exact h (congrArg (fun e => (E.edge e).val) hab)
    · intro h he; exact h (E.edge_injective (Subtype.ext he))
  change ((E.edge a).val ≠ (E.edge b).val ∧
    ∀v ∈ s(E.parent b.val,b.val), ¬ (G.deleteEdges {(E.edge a).val}).Reachable r v) ↔ _
  simp only [Sym2.mem_iff,forall_eq_or_imp,forall_eq]
  rw [hne,deleted_reachable_iff_not_ancestor,deleted_reachable_iff_not_ancestor]
  simp only [not_not]
  constructor
  · rintro ⟨h,_,ha⟩; exact ⟨h,ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨h,((rooted_ancestor_parent E (fun he => h (Subtype.ext he))).mp ha).2,ha⟩

end ExactPath.OrderedPattern
