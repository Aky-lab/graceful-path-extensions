import ExactPath.RootedTreeInduction

namespace ExactPath
universe u

/-- An actual rooted graph presented by one incoming edge per nonroot vertex,
with a topological numbering witnessing that parent chains terminate. -/
structure RootedEdgeEncoding {V : Type u} (G : SimpleGraph V) (r : V) where
  parent : V → V
  rank : V → ℕ
  rank_injective : Function.Injective rank
  root_rank : rank r = 0
  parent_root : parent r = r
  parent_lt : ∀ v, v ≠ r → rank (parent v) < rank v
  adj_iff : ∀ v w, G.Adj v w ↔
    (v ≠ r ∧ parent v = w) ∨ (w ≠ r ∧ parent w = v)

namespace RootedEdgeEncoding

noncomputable def transport {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    {r : V} (E : RootedEdgeEncoding G r) (e : G ≃g H) :
    RootedEdgeEncoding H (e r) where
  parent w := e (E.parent (e.symm w))
  rank w := E.rank (e.symm w)
  rank_injective := E.rank_injective.comp e.symm.injective
  root_rank := by simpa using E.root_rank
  parent_root := by simp [E.parent_root]
  parent_lt w hw := by
    simpa using E.parent_lt (e.symm w) (by intro h; apply hw; simpa using congrArg e h)
  adj_iff v w := by
    have he (x : V) (y : W) : e x = y ↔ x = e.symm y := by
      constructor
      · intro h; simpa using congrArg e.symm h
      · intro h; simpa using congrArg e h
    have hn (y : W) : e.symm y ≠ r ↔ y ≠ e r := by
      constructor
      · intro h h'; apply h; simpa using congrArg e.symm h'
      · intro h h'; apply h; simpa using congrArg e h'
    simpa only [e.symm.map_adj_iff, hn, he] using E.adj_iff (e.symm v) (e.symm w)

noncomputable def singleton {V : Type u} [Subsingleton V]
    (G : SimpleGraph V) (r : V) : RootedEdgeEncoding G r where
  parent := id
  rank := fun _ => 0
  rank_injective := fun _ _ _ => Subsingleton.elim _ _
  root_rank := rfl
  parent_root := rfl
  parent_lt v hv := (hv (Subsingleton.elim _ _)).elim
  adj_iff v w := by
    have hv : v = r := Subsingleton.elim _ _
    have hw : w = r := Subsingleton.elim _ _
    subst v; subst w; simp

noncomputable def attachLeaf {V : Type u} [Fintype V] {G : SimpleGraph V}
    {r : V} (E : RootedEdgeEncoding G r) (a : V) :
    RootedEdgeEncoding (bridgeGraph G (⊥ : SimpleGraph (Fin 1)) a 0) (.inl r) := by
  classical
  let M := Finset.univ.sup E.rank + 1
  have hM (v : V) : E.rank v < M := by
    exact Nat.lt_succ_of_le (Finset.le_sup (f := E.rank) (Finset.mem_univ v))
  let p : V ⊕ Fin 1 → V ⊕ Fin 1 := Sum.elim (fun v => .inl (E.parent v)) (fun _ => .inl a)
  let k : V ⊕ Fin 1 → ℕ := Sum.elim E.rank (fun _ => M)
  refine ⟨p, k, ?_, E.root_rank, congrArg Sum.inl E.parent_root, ?_, ?_⟩
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (E.rank_injective h)
      | inr y => exact ((ne_of_lt (hM x)) h).elim
    | inr x =>
      cases y with
      | inl y => exact ((ne_of_lt (hM y)) h.symm).elim
      | inr y => exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro x hx
    cases x with
    | inl x => exact E.parent_lt x (by simpa using hx)
    | inr x => exact hM a
  · intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y => simpa [p] using E.adj_iff x y
      | inr y =>
        have hy : y = 0 := Subsingleton.elim _ _
        subst y
        simp [p, eq_comm]
    | inr x =>
      cases y with
      | inl y =>
        have hx : x = 0 := Subsingleton.elim _ _
        subst x
        simp [p, eq_comm]
      | inr y => simp [p]

variable {V : Type u} {G : SimpleGraph V} {r : V}

 theorem parent_ne (E : RootedEdgeEncoding G r) {v : V} (hv : v ≠ r) :
    E.parent v ≠ v := by
  intro h
  have := E.parent_lt v hv
  rw [h] at this
  exact Nat.lt_irrefl _ this

 theorem parent_adj (E : RootedEdgeEncoding G r) {v : V} (hv : v ≠ r) :
    G.Adj (E.parent v) v := (E.adj_iff _ _).2 (Or.inr ⟨hv, rfl⟩)

/-- Each nonroot vertex names its incoming undirected edge. -/
def edge (E : RootedEdgeEncoding G r) (v : {v : V // v ≠ r}) : G.edgeSet :=
  ⟨s(E.parent v.val, v.val), E.parent_adj v.property⟩

 theorem edge_injective (E : RootedEdgeEncoding G r) : Function.Injective E.edge := by
  intro v w h
  have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases h' with h' | h'
  · exact Subtype.ext h'.2
  · have hv := E.parent_lt v.val v.property
    have hw := E.parent_lt w.val w.property
    rw [h'.1] at hv
    rw [← h'.2] at hw
    omega

 theorem edge_surjective (E : RootedEdgeEncoding G r) : Function.Surjective E.edge := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ v w =>
    rcases (E.adj_iff v w).mp he with ⟨hv, hp⟩ | ⟨hw, hp⟩
    · refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
      change s(E.parent v, v) = s(v, w)
      rw [hp]
      exact Sym2.eq_swap
    · refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
      change s(E.parent w, w) = s(v, w)
      rw [hp]

/-- The actual graph edge set is in bijection with the nonroot vertices. -/
noncomputable def edgeEquiv (E : RootedEdgeEncoding G r) :
    {v : V // v ≠ r} ≃ G.edgeSet :=
  Equiv.ofBijective E.edge ⟨E.edge_injective, E.edge_surjective⟩

/-- Rooted ancestry is the reflexive transitive closure of incoming edges. -/
def Ancestor (E : RootedEdgeEncoding G r) : V → V → Prop :=
  Relation.ReflTransGen (fun v w => w ≠ r ∧ E.parent w = v)

 theorem root_ancestor (E : RootedEdgeEncoding G r) (v : V) : E.Ancestor r v := by
  suffices ∀ n v, E.rank v = n → E.Ancestor r v from this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    by_cases hvr : v = r
    · subst v; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail
        (ih (E.rank (E.parent v)) (hv ▸ E.parent_lt v hvr) _ rfl) ⟨hvr, rfl⟩

 theorem ancestor_rank_le (E : RootedEdgeEncoding G r) {v w : V}
    (h : E.Ancestor v w) : E.rank v ≤ E.rank w := by
  induction h with
  | refl => exact le_rfl
  | tail h hstep ih =>
    exact ih.trans (by
      obtain ⟨hne, hp⟩ := hstep
      subst hp
      exact (E.parent_lt _ hne).le)

/-- The extracted numbering can always be compressed to a permutation of the
finite vertices, still putting every parent before its child. -/
theorem exists_topologicalEnumeration [Fintype V] (E : RootedEdgeEncoding G r) :
    ∃ e : Fin (Fintype.card V) ≃ V, StrictMono (E.rank ∘ e) := by
  classical
  letI : LinearOrder V := LinearOrder.lift' E.rank E.rank_injective
  let e := Fintype.orderIsoFinOfCardEq V rfl
  exact ⟨e.toEquiv, fun _ _ h => e.strictMono h⟩

/-- Enumerate incoming edges so that a parent's incoming edge, when it exists,
appears before the child's incoming edge. -/
theorem exists_childEnumeration [Fintype V] [DecidableEq V]
    (E : RootedEdgeEncoding G r) :
    ∃ e : Fin (Fintype.card {v : V // v ≠ r}) ≃ {v : V // v ≠ r},
      ∀ i j, E.parent (e j).val = (e i).val → i < j := by
  classical
  let k : {v : V // v ≠ r} → ℕ := fun v => E.rank v.val
  have hk : Function.Injective k := E.rank_injective.comp Subtype.val_injective
  letI : LinearOrder {v : V // v ≠ r} := LinearOrder.lift' k hk
  let e := Fintype.orderIsoFinOfCardEq {v : V // v ≠ r} rfl
  refine ⟨e.toEquiv, ?_⟩
  intro i j h
  change E.parent (e j).val = (e i).val at h
  have hr := E.parent_lt (e j).val (e j).property
  rw [h] at hr
  exact e.lt_iff_lt.mp hr

/-- An ordered enumeration determines a unique earlier parent reference, or
an attachment directly to the root. -/
theorem parent_reference {n : ℕ} (E : RootedEdgeEncoding G r)
    (e : Fin n ≃ {v : V // v ≠ r})
    (horder : ∀ i j, E.parent (e j).val = (e i).val → i < j) (i : Fin n) :
    E.parent (e i).val = r ∨
      ∃! j : Fin n, j < i ∧ E.parent (e i).val = (e j).val := by
  classical
  by_cases h : E.parent (e i).val = r
  · exact Or.inl h
  · right
    let p : {v : V // v ≠ r} := ⟨E.parent (e i).val, h⟩
    let j := e.symm p
    have hj : E.parent (e i).val = (e j).val := by simp [j, p]
    refine ⟨j, ⟨horder j i hj, hj⟩, ?_⟩
    intro k hk
    apply e.injective
    exact Subtype.ext (hk.2.symm.trans hj)

/-- Every finite rooted tree encoding supplies a finite, root-based recursive
attachment schedule, without assuming parent references as extra data. -/
theorem exists_parentReferences [Fintype V] [DecidableEq V]
    (E : RootedEdgeEncoding G r) :
    ∃ e : Fin (Fintype.card {v : V // v ≠ r}) ≃ {v : V // v ≠ r},
      ∀ i, E.parent (e i).val = r ∨
        ∃! j, j < i ∧ E.parent (e i).val = (e j).val := by
  obtain ⟨e, he⟩ := E.exists_childEnumeration
  exact ⟨e, E.parent_reference e he⟩

end RootedEdgeEncoding

/-- Every finite actual tree admits a rooted edge encoding; no ordering or
parent function is assumed as input. -/
theorem exists_rootedEdgeEncoding {V : Type u} [Fintype V]
    (G : SimpleGraph V) (r : V) (hG : G.IsTree) : Nonempty (RootedEdgeEncoding G r) := by
  apply rooted_tree_leaf_induction (fun _ G r => Nonempty (RootedEdgeEncoding G r))
    (hiso := ?_) (hsingle := ?_) (hleaf := ?_) G r hG
  · intro V W G H e r h
    exact ⟨h.some.transport e⟩
  · intro V _ _ G r
    exact ⟨RootedEdgeEncoding.singleton G r⟩
  · intro V _ G r a _ h
    exact ⟨h.some.attachLeaf a⟩

end ExactPath
