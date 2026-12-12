import ExactPath.StarPreparedAssembly

/-! Theorem 2: arbitrary many exact path connections between bounded trees. -/
namespace ExactPath
universe u

/-- The source's computable additive constant. The seed search is exhaustive;
this statement does not assert a practical evaluation-time bound. -/
def manyConnectorBound (b : ℕ) : ℕ := 260*UniformTailSeed.c b+120

/-- A central tree and arbitrarily many peripheral trees of order at most `b`,
joined at prescribed (possibly repeated) ports by exact path lengths in
`[short, short+spread]`, are graceful under the source bound. The distinguished
connector is merely an indexing choice; no initial labeling is supplied. -/
theorem many_connector_graceful {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (r : Fin h → C) (s : ∀ i, P i)
    (b L₀ : ℕ) (L : Fin h → ℕ) (short spread : ℕ)
    (hG : G.IsTree) (hH : H.IsTree) (hQ : ∀ i,(Q i).IsTree)
    (hC : Fintype.card C≤b) (hD : Fintype.card D≤b)
    (hP : ∀ i,Fintype.card (P i)≤b)
    (h₀ : short≤L₀ ∧ L₀≤short+spread)
    (hL : ∀ i,short≤L i ∧ L i≤short+spread)
    (hbound : 80*spread+manyConnectorBound b≤short) :
    Graceful (starConnectorGraph G H Q r₀ s₀ r s (L₀-1) (fun i => L i-1)) := by
  classical
  have hbc := UniformTailSeed.le_c b
  have hb := StarConnector.source_budgets short spread b (UniformTailSeed.c b) hbc hbound
  obtain ⟨A⟩ := StarConnector.exists_preparation G H Q r₀ s₀ s b L₀ L hG hH hQ
    hC hD hP (by omega) (fun i => by have := (hL i).1; omega)
  have hg := A.graceful r b short spread hbc hC hD hP h₀ hL hbound
  exact (graceful_iso_iff (A.graphIso r)).mp hg

/-- Theorem 2 with explicit actual-tree semantics and no numbering requirement.
`Nat.card` removes the need to supply finite enumeration data. -/
theorem many_connector_theorem {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    [Finite C] [Finite D] [∀ i, Finite (P i)]
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (r : Fin h → C) (s : ∀ i, P i)
    (b L₀ : ℕ) (L : Fin h → ℕ) (short spread : ℕ)
    (hG : G.IsTree) (hH : H.IsTree) (hQ : ∀ i,(Q i).IsTree)
    (hC : Nat.card C≤b) (hD : Nat.card D≤b)
    (hP : ∀ i,Nat.card (P i)≤b)
    (h₀ : short≤L₀ ∧ L₀≤short+spread)
    (hL : ∀ i,short≤L i ∧ L i≤short+spread)
    (hbound : 80*spread+manyConnectorBound b≤short) :
    (starConnectorGraph G H Q r₀ s₀ r s (L₀-1) (fun i => L i-1)).IsTree ∧
      Graceful (starConnectorGraph G H Q r₀ s₀ r s (L₀-1) (fun i => L i-1)) := by
  classical
  letI := Fintype.ofFinite C
  letI := Fintype.ofFinite D
  letI : ∀ i,Fintype (P i) := fun i => Fintype.ofFinite (P i)
  exact ⟨starConnectorGraph_isTree G H Q r₀ s₀ r s _ _ hG hH hQ,
    many_connector_graceful G H Q r₀ s₀ r s b L₀ L short spread hG hH hQ
      (by simpa [Nat.card_eq_fintype_card] using hC)
      (by simpa [Nat.card_eq_fintype_card] using hD)
      (fun i => by simpa [Nat.card_eq_fintype_card] using hP i) h₀ hL hbound⟩

end ExactPath
