import ExactPath.PendantInternalSite

/-! Literal graph semantics for the pendant corollaries: original adjacency,
exact number of added vertices, and treehood. No abstract target-isomorphism
or labeling oracle is used. -/
namespace ExactPath.PendantSites
open scoped BigOperators
variable {V I : Type} (G : SimpleGraph V) (parent : I → V)

abbrev PositiveVertex (L : I → ℕ) :=
  ComponentSubdivision.Vertex (host G parent) (counts G parent L)

 theorem positive_old_adj (L : I → ℕ) (v w : V) :
    (positiveGraph G parent L).Adj (.inl (.inl v)) (.inl (.inl w)) ↔ G.Adj v w := by
  classical
  change (∃ e, counts G parent L e=0 ∧ s(.inl v,.inl w)=e.val) ↔ _
  constructor
  · rintro ⟨e,_,he⟩
    obtain ⟨x,rfl⟩ := (edgeEquiv G parent).surjective e
    cases x with
    | inl x =>
      have hh : s(v,w)=x.val := Sym2.map.injective Sum.inl_injective he
      change s(v,w) ∈ G.edgeSet
      rw [hh]
      exact x.property
    | inr i =>
      change s((Sum.inl v : V⊕I),Sum.inl w)=s(Sum.inl (parent i),Sum.inr i) at he
      simp only [Sym2.eq_iff,Sum.inl_ne_inr,and_false,false_and,or_false] at he
  · intro h
    refine ⟨edge G parent (.inl ⟨s(v,w),h⟩),counts_edge G parent L _,rfl⟩

 theorem positive_vertex_card [Finite V] [Fintype I] (L : I → ℕ)
    (hL : ∀ i,0<L i) :
    Nat.card (PositiveVertex G parent L)=Nat.card V+∑ i,L i := by
  classical
  letI : Fintype (host G parent).edgeSet := Fintype.ofFinite _
  change Nat.card ((V⊕I) ⊕ (Σ e : (host G parent).edgeSet,Fin (counts G parent L e))) = _
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [counts_sum]
  have hs : (∑ i,L i)=(∑ i,(L i-1))+Fintype.card I := by
    have hi : L=fun i=>(L i-1)+1 := by funext i;have := hL i;omega
    conv_lhs => rw [hi]
    rw [Finset.sum_add_distrib]
    simp
  rw [Nat.card_eq_fintype_card (α:=I)]
  omega

abbrev Vertex [Fintype I] (L : I → ℕ) :=
  PositiveVertex G (fun i : active L=>parent i.val) (fun i=>L i.val)

 theorem vertex_card [Finite V] [Fintype I] (L : I → ℕ) :
    Nat.card (Vertex G parent L)=Nat.card V+∑ i,L i := by
  change Nat.card (PositiveVertex G (fun i : active L=>parent i.val) (fun i=>L i.val))=_
  rw [positive_vertex_card G (fun i : active L=>parent i.val) (fun i=>L i.val)
    (fun i=>(mem_active L i.val).mp i.property),active_sum]

 theorem old_adj [Fintype I] (L : I → ℕ) (v w : V) :
    (graph G parent L).Adj (.inl (.inl v)) (.inl (.inl w)) ↔ G.Adj v w :=
  positive_old_adj _ _ _ v w

abbrev MarkedPositiveVertex (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :=
  ComponentSubdivision.Vertex (host G parent) (markedCounts G parent e a L)

 theorem marked_positive_vertex_card [Finite V] [Fintype I]
    (e : G.edgeSet) (a : ℕ) (L : I → ℕ) (hL : ∀ i,0<L i) :
    Nat.card (MarkedPositiveVertex G parent e a L)=Nat.card V+a+∑ i,L i := by
  classical
  letI : Fintype (host G parent).edgeSet := Fintype.ofFinite _
  change Nat.card ((V⊕I) ⊕ (Σ x : (host G parent).edgeSet,Fin (markedCounts G parent e a L x))) = _
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [markedCounts_sum]
  have hs : (∑ i,L i)=(∑ i,(L i-1))+Fintype.card I := by
    have hi : L=fun i=>(L i-1)+1 := by funext i;have := hL i;omega
    conv_lhs => rw [hi]
    rw [Finset.sum_add_distrib]
    simp
  rw [Nat.card_eq_fintype_card (α:=I)]
  omega

abbrev MarkedVertex [Fintype I] (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :=
  MarkedPositiveVertex G (fun i : active L=>parent i.val) e a (fun i=>L i.val)

 theorem marked_vertex_card [Finite V] [Fintype I] (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :
    Nat.card (MarkedVertex G parent e a L)=Nat.card V+a+∑ i,L i := by
  change Nat.card (MarkedPositiveVertex G (fun i : active L=>parent i.val) e a (fun i=>L i.val))=_
  rw [marked_positive_vertex_card G (fun i : active L=>parent i.val) e a (fun i=>L i.val)
    (fun i=>(mem_active L i.val).mp i.property),active_sum]

 theorem marked_graph_isTree [Finite V] [Fintype I] (hG : G.IsTree)
    (e : G.edgeSet) (a : ℕ) (L : I → ℕ) :
    (markedGraph G parent e a L).IsTree :=
  ComponentSubdivision.isTree _ _ _ (host_isTree _ _ hG)

end ExactPath.PendantSites
