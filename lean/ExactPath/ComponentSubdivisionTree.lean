import ExactPath.ComponentSubdivisionGraph

/-! # Treehood and exact edge identities of literal simultaneous subdivisions -/
namespace ExactPath.ComponentSubdivision

universe u
variable {V : Type u} (G : SimpleGraph V) (O : Orientation G) (k : G.edgeSet → ℕ)

 theorem left_reachable_internal (e : G.edgeSet) (j : Fin (k e)) :
    (graph G O k).Reachable (.inl (O.left e)) (.inr ⟨e,j⟩) := by
  induction hn : j.val using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hj : j.val = 0
    · exact (show (graph G O k).Adj (.inl (O.left e)) (.inr ⟨e,j⟩) from
        Or.inl ⟨rfl,hj⟩).reachable
    · let i : Fin (k e) := ⟨j.val-1,by have := j.isLt; omega⟩
      have hi : i.val < n := by dsimp [i]; omega
      exact (ih i.val hi i rfl).trans
        (show (graph G O k).Adj (.inr ⟨e,i⟩) (.inr ⟨e,j⟩) from
          ⟨rfl,Or.inl (by dsimp [i]; omega)⟩).reachable

 theorem left_reachable_right (e : G.edgeSet) :
    (graph G O k).Reachable (.inl (O.left e)) (.inl (O.right e)) := by
  by_cases hk : k e = 0
  · exact (show (graph G O k).Adj (.inl (O.left e)) (.inl (O.right e)) from
      ⟨e,hk,O.endpoints e⟩).reachable
  · let j : Fin (k e) := ⟨k e-1,by omega⟩
    exact (left_reachable_internal G O k e j).trans
      (show (graph G O k).Adj (.inr ⟨e,j⟩) (.inl (O.right e)) from
        Or.inr ⟨rfl,by dsimp [j]; omega⟩).reachable

 theorem old_reachable_of_adj {x y : V} (hxy : G.Adj x y) :
    (graph G O k).Reachable (.inl x) (.inl y) := by
  let e : G.edgeSet := ⟨s(x,y),hxy⟩
  have hp := O.endpoints e
  change s(O.left e,O.right e) = s(x,y) at hp
  rcases Sym2.eq_iff.mp hp with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simpa only [hx,hy] using left_reachable_right G O k e
  · simpa only [hx,hy] using (left_reachable_right G O k e).symm

 theorem old_reachable_of_walk {x y : V} (w : G.Walk x y) :
    (graph G O k).Reachable (.inl x) (.inl y) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h w ih => exact (old_reachable_of_adj G O k h).trans ih

 theorem connected (hG : G.Connected) : (graph G O k).Connected := by
  obtain ⟨r⟩ := hG.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl r,?_⟩
  intro x
  cases x with
  | inl x => obtain ⟨w⟩ := hG r x; exact old_reachable_of_walk G O k w
  | inr x =>
    obtain ⟨w⟩ := hG r (O.left x.1)
    exact (old_reachable_of_walk G O k w).trans (left_reachable_internal G O k x.1 x.2)

 theorem card_tokens [Finite V] (hG : G.IsTree) :
    Nat.card (Token G k) + 1 = Nat.card (Vertex G k) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have he := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  change Nat.card (Σ e : G.edgeSet, Fin (k e+1)) + 1 =
    Nat.card (V ⊕ (Σ e : G.edgeSet, Fin (k e)))
  rw [Nat.card_sum,Nat.card_sigma,Nat.card_sigma]
  simp only [Nat.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one]
  have hE : Nat.card G.edgeSet = Fintype.card G.edgeSet := Nat.card_eq_fintype_card
  omega

/-- Literal subdivisions of actual finite trees are trees, for every independent
choice of internal-vertex counts, including zero. -/
theorem isTree [Finite V] (hG : G.IsTree) : (graph G O k).IsTree := by
  have hc := connected G O k hG.connected
  have he := Nat.card_le_card_of_surjective _ (tokenEdge_surjective G O k)
  have hv := hc.card_vert_le_card_edgeSet_add_one
  have ht := card_tokens G k hG
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc,by omega⟩

/-- Every edge of every subdivided path has a unique literal source-edge token. -/
noncomputable def tokenEdgeEquiv [Finite V] (hG : G.IsTree) :
    Token G k ≃ (graph G O k).edgeSet :=
  Equiv.ofBijective (tokenEdge G O k) <|
    (tokenEdge_surjective G O k).bijective_of_nat_card_le (by
      have hs := (SimpleGraph.isTree_iff_connected_and_card.mp (isTree G O k hG)).2
      have ht := card_tokens G k hG
      omega)

end ExactPath.ComponentSubdivision
