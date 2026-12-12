import ExactPath.FourLeafPatternTheorem

/-! The old two-internal-edge conclusion follows from the stronger checked
four-site theorem, without a residue restriction or a growth-ratio hypothesis. -/
namespace ExactPath.ComparableSites
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern
open scoped BigOperators

noncomputable def twoCounts {V : Type} (G : SimpleGraph V)
    (e f : G.edgeSet) (a b : ℕ) : G.edgeSet → ℕ := by
  classical
  exact fun x => if x=e then a else if x=f then b else 0

noncomputable def twoSubdivision {V : Type} (G : SimpleGraph V)
    (e f : G.edgeSet) (a b : ℕ) :=
  graph G (canonicalOrientation G) (twoCounts G e f a b)

/-- Every pair of independent counts eventually works, stronger than the
historical sufficient condition on their absolute difference. Counts denote
new internal vertices on the two actual original edges. -/
theorem two_internal_total_threshold {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (e f : G.edgeSet) (hef : e≠f) :
    ∃ N : ℕ,∀ a b : ℕ,N≤a+b → Alpha (twoSubdivision G e f a b) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  let S : Set G.edgeSet := (↑({e,f} : Finset G.edgeSet))
  have hS : Nat.card S≤4 := by
    change Nat.card (↥(↑({e,f} : Finset G.edgeSet) : Set G.edgeSet))≤4
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]
    simp [hef]
  obtain ⟨N,hN⟩ := FourLeafPattern.total_length_threshold G S hG
    (FourLeafPattern.four_site_pattern_bound G S hG hS)
  refine ⟨N,?_⟩
  intro a b hab
  apply hN (twoCounts G e f a b)
  · intro x hx
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    simp [twoCounts,hx.1,hx.2]
  · have hs : (∑ x,twoCounts G e f a b x)=a+b := by
      have hc : twoCounts G e f a b = fun x =>
          (if x=e then a else 0)+(if x=f then b else 0) := by
        funext x
        dsimp [twoCounts]
        split_ifs <;> simp_all
      rw [hc,Finset.sum_add_distrib]
      simp
    simpa only [hs] using hab

/-- The source's stated absolute-difference sufficient condition, on the
identical original-edge target and with all nonnegative counts admitted. -/
theorem two_internal_difference_threshold {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (e f : G.edgeSet) (hef : e≠f) :
    ∃ N : ℕ,∀ a b : ℕ,N≤Nat.dist a b → Alpha (twoSubdivision G e f a b) := by
  obtain ⟨N,hN⟩ := two_internal_total_threshold G hG e f hef
  refine ⟨N,?_⟩
  intro a b hab
  apply hN a b
  simp only [Nat.dist] at hab
  omega


/-- The stronger literal finite-exception statement for both nonnegative
internal counts, including bounded-difference and zero-coordinate regimes. -/
theorem two_internal_exceptions_finite {V : Type} [Finite V] (G : SimpleGraph V)
    (hG : G.IsTree) (e f : G.edgeSet) (hef : e≠f) :
    {ab : ℕ×ℕ | ¬Alpha (twoSubdivision G e f ab.1 ab.2)}.Finite := by
  obtain ⟨N,hN⟩ := two_internal_total_threshold G hG e f hef
  apply ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset
  rintro ⟨a,b⟩ hab
  have hn : a+b<N := by
    by_contra hh
    exact hab (hN a b (by omega))
  exact ⟨by change a≤N;omega,by change b≤N;omega⟩

end ExactPath.ComparableSites
