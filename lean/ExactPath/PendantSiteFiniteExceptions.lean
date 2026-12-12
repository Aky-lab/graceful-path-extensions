import ExactPath.PendantSiteSemantics

/-! Finite-exception forms of the nonnegative pendant corollary. -/
namespace ExactPath.PendantSites
open scoped BigOperators

 theorem finite_of_total_threshold {I : Type} [Fintype I] (P : (I → ℕ) → Prop)
    (hP : ∃ N : ℕ,∀ L : I → ℕ,N≤∑ i,L i → P L) : {L | ¬P L}.Finite := by
  obtain ⟨N,hN⟩ := hP
  apply (Set.Finite.pi (fun _ : I=>Set.finite_Iic N)).subset
  intro L hL i _
  change L i≤N
  have hsum : (∑ i,L i)<N := by
    by_contra hn
    exact hL (hN L (by omega))
  have hi : L i≤∑ j,L j := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  omega

 theorem pendant_exceptions_finite {V I : Type} [Finite V] [Fintype I]
    (G : SimpleGraph V) (parent : I → V) (hG : G.IsTree) (hI : Nat.card I≤4) :
    {L : I → ℕ | ¬Alpha (graph G parent L)}.Finite :=
  finite_of_total_threshold _ (pendant_threshold G parent hG hI)

 theorem three_pendant_exceptions_finite {V : Type} [Finite V]
    (G : SimpleGraph V) (hG : G.IsTree) (parent : Fin 3 → V) :
    {L : Fin 3 → ℕ | ¬Alpha (graph G parent L)}.Finite :=
  pendant_exceptions_finite G parent hG (by simp)


 theorem mixed_exceptions_finite {V : Type} [Finite V]
    (G : SimpleGraph V) (hG : G.IsTree) (e : G.edgeSet) (p : V) :
    {ab : ℕ×ℕ | ¬Alpha (mixedGraph G e p ab.1 ab.2)}.Finite := by
  obtain ⟨N,hN⟩ := mixed_threshold G hG e p
  apply ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset
  rintro ⟨a,b⟩ hab
  have hn : a+b<N := by
    by_contra hh
    exact hab (hN a b (by omega))
  exact ⟨by change a≤N;omega,by change b≤N;omega⟩

end ExactPath.PendantSites
