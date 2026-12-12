import ExactPath.SparseSizeCorrection

namespace ExactPath.SparseSizeCorrection

/-- The graph is built from the literal depth sequence, with no supplied routing
or connectivity certificate. Repeated adjacent names create no loops. -/
def nameAdjacency {G : Type*} (name : ℕ → G) (q : ℕ) : SimpleGraph G where
  Adj a b := a ≠ b ∧ ∃ k < q,
    (name k=a ∧ name (k+1)=b) ∨ (name k=b ∧ name (k+1)=a)
  symm := by
    rintro a b ⟨hne,k,hk,h⟩
    exact ⟨hne.symm,k,hk,h.symm⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

theorem consecutive_reachable {G : Type*} (name : ℕ → G) (q k : ℕ)
    (hk : k<q) : (nameAdjacency name q).Reachable (name k) (name (k+1)) := by
  by_cases h : name k=name (k+1)
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨h,k,hk,Or.inl ⟨rfl,rfl⟩⟩

theorem first_reachable {G : Type*} (name : ℕ → G) (q k : ℕ)
    (hk : k≤q) : (nameAdjacency name q).Reachable (name 0) (name k) := by
  induction k with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ k ih => exact (ih (by omega)).trans (consecutive_reachable name q k (by omega))

/-- Covering all group names by a nonempty finite sequence proves connectivity. -/
theorem nameAdjacency_connected {G : Type*} (name : ℕ → G) (q : ℕ)
    (covers : ∀ g, ∃ k ≤ q, name k=g) : (nameAdjacency name q).Connected := by
  letI : Nonempty G := ⟨name 0⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨i,hi,rfl⟩ := covers a
  obtain ⟨j,hj,rfl⟩ := covers b
  exact (first_reachable name q i hi).symm.trans (first_reachable name q j hj)

/-- The selected tree has exactly `m-1` edges, and every tree edge has an actual
adjacent-depth witness. This is derived from the sequence, not an assumption. -/
theorem exists_witnessed_tree {G : Type*} [Fintype G]
    (name : ℕ → G) (q : ℕ) (covers : ∀ g, ∃ k ≤ q, name k=g) :
    ∃ T : SimpleGraph G, T.IsTree ∧
      Nat.card T.edgeSet + 1 = Fintype.card G ∧
      (∀ a b, T.Adj a b → ∃ k < q,
        (name k=a ∧ name (k+1)=b) ∨ (name k=b ∧ name (k+1)=a)) := by
  classical
  obtain ⟨T,hle,hT⟩ := (nameAdjacency_connected name q covers).exists_isTree_le
  refine ⟨T,hT,?_,?_⟩
  · simpa only [Nat.card_eq_fintype_card,← T.edgeFinset_card] using hT.card_edgeFinset
  · intro a b hab
    exact (hle hab).2

/-- An unoriented graph edge admits an actual sequence boundary witness. -/
theorem edge_boundary_witness {G : Type*} (name : ℕ → G) (q : ℕ)
    {T : SimpleGraph G} (hle : T ≤ nameAdjacency name q) (e : T.edgeSet) :
    ∃ k < q, s(name k,name (k+1)) = e.val := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨k,hk,h⟩ := (hle he).2
    refine ⟨k,hk,?_⟩
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp [ha,hb]
    · simp [ha,hb,Sym2.eq_swap]

/-- Choose one literal boundary for each tree edge. Different edges necessarily
get different boundaries, hence the number of selected boundaries is `m-1`. -/
theorem exists_selected_boundaries {G : Type*} [Fintype G]
    (name : ℕ → G) (q : ℕ) (covers : ∀ g, ∃ k ≤ q, name k=g) :
    ∃ (T : SimpleGraph G) (boundary : T.edgeSet → ℕ),
      T.IsTree ∧ Function.Injective boundary ∧
      (∀ e, boundary e < q ∧ s(name (boundary e),name (boundary e+1))=e.val) ∧
      (∃ S : Finset ℕ, (∀ k, k ∈ S ↔ ∃ e, boundary e=k) ∧
        S.card + 1 = Fintype.card G) := by
  classical
  obtain ⟨T,hle,hT⟩ := (nameAdjacency_connected name q covers).exists_isTree_le
  choose boundary hb he using edge_boundary_witness name q hle
  have hinj : Function.Injective boundary := by
    intro e f h
    apply Subtype.ext
    rw [← he e, ← he f,h]
  refine ⟨T,boundary,hT,hinj,fun e => ⟨hb e,he e⟩,
    Finset.univ.image boundary,?_,?_⟩
  · intro k; simp
  ·
    have hc : (Finset.univ.image boundary).card = Fintype.card T.edgeSet := by
      exact (Finset.card_image_of_injective _ hinj).trans (Finset.card_univ)
    rw [hc]
    have ht := hT.card_edgeFinset
    rw [T.edgeFinset_card] at ht
    exact ht

end ExactPath.SparseSizeCorrection
