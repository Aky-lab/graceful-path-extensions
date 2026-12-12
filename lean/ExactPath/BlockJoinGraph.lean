import ExactPath.Basic
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finite.Card

namespace ExactPath

universe u v
variable {V : Type u} {W : Type v}

/-- Preserve both graphs and add just the edge between the marked vertices. -/
def bridgeGraph (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    SimpleGraph (V ⊕ W) := G.sum H ⊔ SimpleGraph.edge (.inl r) (.inr w)

@[simp] theorem bridgeGraph_adj_inl (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (x y : V) :
    (bridgeGraph G H r w).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  simp [bridgeGraph, SimpleGraph.sum, SimpleGraph.edge_adj]

@[simp] theorem bridgeGraph_adj_inr (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (x y : W) :
    (bridgeGraph G H r w).Adj (.inr x) (.inr y) ↔ H.Adj x y := by
  simp [bridgeGraph, SimpleGraph.sum, SimpleGraph.edge_adj]

@[simp] theorem bridgeGraph_adj_cross (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (x : V) (y : W) :
    (bridgeGraph G H r w).Adj (.inl x) (.inr y) ↔ x = r ∧ y = w := by
  simp [bridgeGraph, SimpleGraph.sum, SimpleGraph.edge_adj, eq_comm]

@[simp] theorem bridgeGraph_adj_cross' (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (x : W) (y : V) :
    (bridgeGraph G H r w).Adj (.inr x) (.inl y) ↔ y = r ∧ x = w := by
  rw [SimpleGraph.adj_comm, bridgeGraph_adj_cross]

/-- Literal edge identifiers: inner edge, bridge, or outer edge. -/
def bridgeEdge (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    G.edgeSet ⊕ Option H.edgeSet → (bridgeGraph G H r w).edgeSet
  | .inl e => ⟨e.val.map Sum.inl, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ x y => simpa using he⟩
  | .inr none => ⟨s(Sum.inl r, Sum.inr w), by simp⟩
  | .inr (some e) => ⟨e.val.map Sum.inr, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ x y => simpa using he⟩

 theorem bridgeEdge_bijective (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    Function.Bijective (bridgeEdge G H r w) := by
  constructor
  · intro a b hab
    have he := congrArg Subtype.val hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        congr 1
        apply Subtype.ext
        exact Sym2.map.injective Sum.inl_injective he
      | inr b =>
        cases b with
        | none =>
          rcases a with ⟨a, ha⟩
          induction a using Sym2.inductionOn with
          | _ x y => simp [bridgeEdge] at he
        | some b =>
          rcases a with ⟨a, ha⟩
          rcases b with ⟨b, hb⟩
          induction a using Sym2.inductionOn with
          | _ x y =>
            induction b using Sym2.inductionOn with
            | _ z t => simp [bridgeEdge] at he
    | inr a =>
      cases b with
      | inl b =>
        rcases b with ⟨b, hb⟩
        cases a with
        | none =>
          induction b using Sym2.inductionOn with
          | _ x y => simp [bridgeEdge] at he
        | some a =>
          rcases a with ⟨a, ha⟩
          induction a using Sym2.inductionOn with
          | _ x y =>
            induction b using Sym2.inductionOn with
            | _ z t => simp [bridgeEdge] at he
      | inr b =>
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some b =>
            rcases b with ⟨b, hb⟩
            induction b using Sym2.inductionOn with
            | _ x y => simp [bridgeEdge] at he
        | some a =>
          cases b with
          | none =>
            rcases a with ⟨a, ha⟩
            induction a using Sym2.inductionOn with
            | _ x y => simp [bridgeEdge] at he
          | some b =>
            congr 2
            apply Subtype.ext
            exact Sym2.map.injective Sum.inr_injective he
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          refine ⟨.inl ⟨s(x,y), by simpa using he⟩, ?_⟩
          rfl
        | inr y =>
          have h : x = r ∧ y = w := by simpa using he
          rcases h with ⟨rfl, rfl⟩
          exact ⟨.inr none, rfl⟩
      | inr x =>
        cases y with
        | inl y =>
          have h : y = r ∧ x = w := by simpa using he
          rcases h with ⟨rfl, rfl⟩
          refine ⟨.inr none, ?_⟩
          apply Subtype.ext
          exact Sym2.eq_swap
        | inr y =>
          refine ⟨.inr (some ⟨s(x,y), by simpa using he⟩), ?_⟩
          rfl

/-- An equivalence of literal edge sets, not merely of edge lengths. -/
noncomputable def bridgeEdgeEquiv (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W) :
    G.edgeSet ⊕ Option H.edgeSet ≃ (bridgeGraph G H r w).edgeSet :=
  Equiv.ofBijective _ (bridgeEdge_bijective G H r w)

@[simp] theorem bridgeEdgeEquiv_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (e : G.edgeSet ⊕ Option H.edgeSet) :
    bridgeEdgeEquiv G H r w e = bridgeEdge G H r w e := rfl

 theorem bridgeGraph_connected (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (hG : G.Connected) (hH : H.Connected) :
    (bridgeGraph G H r w).Connected := hG.sum_sup_edge hH

 theorem bridgeGraph_isTree_finite [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (hG : G.IsTree) (hH : H.IsTree) :
    (bridgeGraph G H r w).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨bridgeGraph_connected G H r w hG.connected hH.connected, ?_⟩
  have hGcard := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  have hHcard := (SimpleGraph.isTree_iff_connected_and_card.mp hH).2
  have hedge := Nat.card_congr (bridgeEdgeEquiv G H r w)
  rw [Nat.card_sum, Finite.card_option] at hedge
  rw [Nat.card_sum]
  omega

/-- Every walk in a disjoint sum stays on its starting side. -/
theorem sum_walk_sameSide (G : SimpleGraph V) (H : SimpleGraph W)
    {a b : V ⊕ W} (p : (G.sum H).Walk a b) :
    ∀ z ∈ p.support, z.isLeft = a.isLeft := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · apply (ih z hz).trans
      cases a <;> cases b <;> simp_all [SimpleGraph.sum]

/-- A disjoint sum is acyclic when both summands are acyclic, without finiteness assumptions. -/
theorem sum_isAcyclic (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : G.IsAcyclic) (hH : H.IsAcyclic) : (G.sum H).IsAcyclic := by
  intro a p hp
  cases a with
  | inl a =>
    let emb : G ↪g G.sum H := SimpleGraph.Embedding.sumInl
    have ha : ((G.sum H).induce (Set.range emb)).IsAcyclic :=
      emb.isoInduceRange.isAcyclic_iff.mp hG
    have hs : ∀ z ∈ p.support, z ∈ Set.range emb := by
      intro z hz
      have hh := sum_walk_sameSide G H p z hz
      cases z with
      | inl z => exact ⟨z, rfl⟩
      | inr z => simp at hh
    apply ha (p.induce (Set.range emb) hs)
    apply (SimpleGraph.Walk.map_isCycle_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (G := G.sum H) (Set.range emb)).toHom)
      (SimpleGraph.Embedding.induce (G := G.sum H) (Set.range emb)).injective).mp
    simpa using hp
  | inr a =>
    let emb : H ↪g G.sum H := SimpleGraph.Embedding.sumInr
    have ha : ((G.sum H).induce (Set.range emb)).IsAcyclic :=
      emb.isoInduceRange.isAcyclic_iff.mp hH
    have hs : ∀ z ∈ p.support, z ∈ Set.range emb := by
      intro z hz
      have hh := sum_walk_sameSide G H p z hz
      cases z with
      | inl z => simp at hh
      | inr z => exact ⟨z, rfl⟩
    apply ha (p.induce (Set.range emb) hs)
    apply (SimpleGraph.Walk.map_isCycle_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (G := G.sum H) (Set.range emb)).toHom)
      (SimpleGraph.Embedding.induce (G := G.sum H) (Set.range emb)).injective).mp
    simpa using hp

/-- Adding one bridge between two trees makes a tree, including infinite trees. -/
theorem bridgeGraph_isTree (G : SimpleGraph V) (H : SimpleGraph W)
    (r : V) (w : W) (hG : G.IsTree) (hH : H.IsTree) :
    (bridgeGraph G H r w).IsTree := by
  refine ⟨bridgeGraph_connected G H r w hG.connected hH.connected, ?_⟩
  apply (sum_isAcyclic G H hG.isAcyclic hH.isAcyclic).sup_edge_of_not_reachable
  rintro ⟨p⟩
  have h := sum_walk_sameSide G H p (.inr w) p.end_mem_support
  simp at h

end ExactPath
