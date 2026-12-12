import ExactPath.TreeBranchPatternLeaves

/-! # A connected induced subtree is an actual edge contraction -/
namespace ExactPath.TreeBranchPattern

universe u
variable {V : Type u} (G : SimpleGraph V)
open ComponentQuotient

/-- Retain exactly the original edges whose two endpoints lie in `S`. -/
def subtreeEdges (S : Set V) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S}

@[simp] theorem mem_subtreeEdges (S : Set V) (a b : V) :
    s(a,b) ∈ subtreeEdges G S ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  simp [subtreeEdges, Sym2.mem_iff]

 theorem subtreeEdges_subset (S : Set V) : subtreeEdges G S ⊆ G.edgeSet :=
  fun _ h => h.1

/-- Identity-preserving edge bijection between the induced subtree and the
original edges retained in the contraction. -/
noncomputable def subtreeEdgeEquiv (S : Set V) :
    (G.induce S).edgeSet ≃ subtreeEdges G S :=
  Equiv.ofBijective (fun e => ⟨e.val.map Subtype.val, by
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => exact (mem_subtreeEdges G S x.val y.val).mpr ⟨he,x.property,y.property⟩⟩)
    ⟨by
      intro e f h
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h), by
      rintro ⟨e,he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        rcases (mem_subtreeEdges G S x y).mp he with ⟨hxy,hx,hy⟩
        exact ⟨⟨s((⟨x,hx⟩ : S),(⟨y,hy⟩ : S)),hxy⟩,rfl⟩⟩

@[simp] theorem subtreeEdgeEquiv_val (S : Set V) (e : (G.induce S).edgeSet) :
    (subtreeEdgeEquiv G S e).val = e.val.map Subtype.val := rfl

 theorem subtree_component_surjective (S : Set V) (hG : G.IsTree)
    (hne : S.Nonempty) :
    Function.Surjective (fun x : S => componentOf G (subtreeEdges G S) x.val) := by
  intro c
  obtain ⟨r,hr⟩ := hne
  by_cases hc : c = componentOf G (subtreeEdges G S) r
  · exact ⟨⟨r,hr⟩,hc.symm⟩
  · obtain ⟨d,hcd⟩ :=
      ((quotient_connected G (subtreeEdges G S) hG (subtreeEdges_subset G S)) c
        (componentOf G (subtreeEdges G S) r)).nonempty_neighborSet_left hc
    have he : s(c,d) ∈ (quotient G (subtreeEdges G S)).edgeSet := hcd
    rw [quotient_edgeSet G (subtreeEdges G S) hG.isAcyclic (subtreeEdges_subset G S)] at he
    obtain ⟨e,he,hed⟩ := he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases (mem_subtreeEdges G S x y).mp he with ⟨_,hx,hy⟩
      simp only [Sym2.map_mk,Sym2.eq_iff] at hed
      rcases hed with ⟨hx',_⟩ | ⟨_,hy'⟩
      · exact ⟨⟨x,hx⟩,hx'⟩
      · exact ⟨⟨y,hy⟩,hy'⟩

 theorem subtree_component_bijective [Finite V] (S : Set V)
    (hG : G.IsTree) (hS : (G.induce S).Connected) :
    Function.Bijective (fun x : S => componentOf G (subtreeEdges G S) x.val) := by
  have ht : (G.induce S).IsTree := ⟨hS,hG.isAcyclic.induce S⟩
  have he := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  have hc := card_components G (subtreeEdges G S) hG (subtreeEdges_subset G S)
  have hh := Nat.card_congr (subtreeEdgeEquiv G S)
  apply (subtree_component_surjective G S hG (Set.nonempty_coe_sort.mp hS.nonempty)).bijective_of_nat_card_le
  omega

/-- Contract every edge outside a connected induced subtree. The resulting
quotient is explicitly isomorphic to that subtree, by the actual component map. -/
noncomputable def subtreeQuotientIso [Finite V] (S : Set V)
    (hG : G.IsTree) (hS : (G.induce S).Connected) :
    G.induce S ≃g quotient G (subtreeEdges G S) where
  toEquiv := Equiv.ofBijective _ (subtree_component_bijective G S hG hS)
  map_rel_iff' := by
    intro x y
    change (quotient G (subtreeEdges G S)).Adj
      (componentOf G (subtreeEdges G S) x.val) (componentOf G (subtreeEdges G S) y.val) ↔
      G.Adj x.val y.val
    constructor
    · intro h
      have he : s(componentOf G (subtreeEdges G S) x.val,
          componentOf G (subtreeEdges G S) y.val) ∈ (quotient G (subtreeEdges G S)).edgeSet := h
      rw [quotient_edgeSet G (subtreeEdges G S) hG.isAcyclic (subtreeEdges_subset G S)] at he
      obtain ⟨e,he,hef⟩ := he
      induction e using Sym2.inductionOn with
      | _ a b =>
        rcases (mem_subtreeEdges G S a b).mp he with ⟨hab,ha,hb⟩
        have hinj := (subtree_component_bijective G S hG hS).1
        simp only [Sym2.map_mk,Sym2.eq_iff] at hef
        rcases hef with ⟨hax,hby⟩ | ⟨hay,hbx⟩
        · have hx : (⟨a,ha⟩ : S) = x := hinj hax
          have hy : (⟨b,hb⟩ : S) = y := hinj hby
          simpa only [← hx,← hy] using hab
        · have hy : (⟨a,ha⟩ : S) = y := hinj hay
          have hx : (⟨b,hb⟩ : S) = x := hinj hbx
          simpa only [← hx,← hy] using hab.symm
    · intro h
      exact quotient_adj_of_selected G (subtreeEdges G S) hG.isAcyclic
        (subtreeEdges_subset G S) ((mem_subtreeEdges G S x.val y.val).mpr
          ⟨h,x.property,y.property⟩)

@[simp] theorem subtreeQuotientIso_apply [Finite V] (S : Set V)
    (hG : G.IsTree) (hS : (G.induce S).Connected) (v : S) :
    subtreeQuotientIso G S hG hS v = componentOf G (subtreeEdges G S) v.val := rfl

/-- Every connected induced subtree has at most as many degree-one leaves as
the ambient finite tree. A one-vertex subtree has zero leaves. -/
theorem subtree_card_leaves_le [Finite V] (S : Set V)
    (hG : G.IsTree) (hS : (G.induce S).Connected) :
    Nat.card (Leaves (G.induce S)) ≤ Nat.card (Leaves G) := by
  have he := Nat.card_congr (isoLeaves (G.induce S) (subtreeQuotientIso G S hG hS))
  rw [he]
  exact quotient_card_leaves_le G (subtreeEdges G S) hG (subtreeEdges_subset G S)

/-- A connected subgraph of a tree automatically contains every ambient edge
between its vertices. This follows from uniqueness of actual paths. -/
theorem connected_subgraph_isInduced (hG : G.IsAcyclic) (H : G.Subgraph)
    (hH : H.coe.Connected) : H.IsInduced := by
  intro x hx y hy hxy
  apply (hH ⟨x,hx⟩ ⟨y,hy⟩).elim_path
  intro p
  have he := hG.path_unique
    (SimpleGraph.Path.map H.hom H.hom_injective p)
    (SimpleGraph.Path.singleton hxy)
  have hh := congrArg (fun q : G.Path x y => q.val.length) he
  change (p.val.map H.hom).length = 1 at hh
  have hl : p.val.length = 1 := (SimpleGraph.Walk.length_map H.hom p.val).symm.trans hh
  exact SimpleGraph.Walk.adj_of_length_eq_one (p := p.val) hl


/-- The leaf bound holds for any nonempty connected subgraph, not only for an
induced subgraph provided as input. -/
theorem connected_subgraph_card_leaves_le [Finite V] (hG : G.IsTree)
    (H : G.Subgraph) (hH : H.coe.Connected) :
    Nat.card (Leaves H.coe) ≤ Nat.card (Leaves G) := by
  have hi := connected_subgraph_isInduced G hG.isAcyclic H hH
  have he : H.coe = G.induce H.verts := by
    ext x y
    exact hi.adj
  rw [he] at hH ⊢
  exact subtree_card_leaves_le G H.verts hG hH

end ExactPath.TreeBranchPattern
