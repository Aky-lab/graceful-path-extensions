import ExactPath.ManyConnectorTheorem

/-! The older close-length note's ratio consequences, directly from the
stronger quantitative many-connector theorem. The additive threshold depends
only on the bounded component order, never the number of components. -/
namespace ExactPath
universe u

/-- The source's 201/200 window implies the modern absolute-spread budget. -/
theorem manyConnector_ratio_budget (b short : ℕ)
    (hshort : 2*manyConnectorBound b≤short) :
    80*(short/200)+manyConnectorBound b≤short := by
  omega

 theorem ratio_length_window (short length : ℕ)
    (hlow : short≤length) (hhigh : 200*length≤201*short) :
    short≤length ∧ length≤short+short/200 := by omega

/-- Literal fixed-catalogue ratio theorem, uniform in the number of copies.
All ports, repeated sites and both connector parities remain unrestricted.
It applies to singleton outer trees, giving the pendant-path consequence. -/
theorem many_connector_ratio {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    [Finite C] [Finite D] [∀ i,Finite (P i)]
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i,SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (r : Fin h → C) (s : ∀ i,P i)
    (b L₀ : ℕ) (L : Fin h → ℕ) (short : ℕ)
    (hG : G.IsTree) (hH : H.IsTree) (hQ : ∀ i,(Q i).IsTree)
    (hC : Nat.card C≤b) (hD : Nat.card D≤b) (hP : ∀ i,Nat.card (P i)≤b)
    (h₀ : short≤L₀ ∧ 200*L₀≤201*short)
    (hL : ∀ i,short≤L i ∧ 200*L i≤201*short)
    (hshort : 2*manyConnectorBound b≤short) :
    (starConnectorGraph G H Q r₀ s₀ r s (L₀-1) (fun i=>L i-1)).IsTree ∧
      Graceful (starConnectorGraph G H Q r₀ s₀ r s (L₀-1) (fun i=>L i-1)) :=
  many_connector_theorem G H Q r₀ s₀ r s b L₀ L short (short/200)
    hG hH hQ hC hD hP (ratio_length_window _ _ h₀.1 h₀.2)
    (fun i=>ratio_length_window _ _ (hL i).1 (hL i).2)
    (manyConnector_ratio_budget b short hshort)

end ExactPath
