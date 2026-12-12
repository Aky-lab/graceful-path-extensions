import ExactPath.ComponentAbsorptionPatternCut
import ExactPath.TreeBranchPatternDegrees

/-! # Small designated sets automatically satisfy the actual pattern bound -/
namespace ExactPath.FourLeafPattern
open ComponentQuotient ComponentAbsorption TreeBranchPattern
universe u

/-- A finite tree with at most n edges has at most n leaves when n is at
least two, including singleton and one-edge trees. -/
theorem leaf_bound_of_edge_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (n : ℕ) (hn : 2≤n)
    (hE : G.edgeFinset.card≤n) : Nat.card (Leaves G)≤n := by
  classical
  let L := Finset.univ.filter (fun v => G.degree v=1)
  have hl : Nat.card (Leaves G)=L.card := card_leaves_eq_filter G
  have hc := hG.card_edgeFinset
  have hle : L.card≤Fintype.card V := Finset.card_le_card (Finset.filter_subset _ _)
  by_contra hb
  have hLc : L.card=n+1 := by omega
  have hVc : Fintype.card V=n+1 := by omega
  have heq : L=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by simp only [Finset.card_univ,hLc,hVc]; omega)
  have hd : ∀ v,G.degree v=1 := by
    intro v
    have hv : v∈L := by rw [heq]; exact Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [hd,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hs
  omega

theorem pattern_leaf_bound_of_site_bound {V : Type u} [Finite V]
    (G : SimpleGraph V) (S : Set G.edgeSet) (hG : G.IsTree)
    (n : ℕ) (hn : 2≤n) (hS : Nat.card S≤n) :
    Nat.card (Leaves (quotient G (originalCut G S)))≤n := by
  classical
  letI : Fintype (Component G (originalCut G S)) := Fintype.ofFinite _
  apply leaf_bound_of_edge_bound _ (quotient_isTree G (originalCut G S) hG
    (originalCut_subset G S)) n hn
  rw [SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,
    quotient_card_edges G (originalCut G S) hG.isAcyclic (originalCut_subset G S),originalCut_card]
  exact hS

theorem four_site_pattern_bound {V : Type u} [Finite V]
    (G : SimpleGraph V) (S : Set G.edgeSet) (hG : G.IsTree) (hS : Nat.card S≤4) :
    Nat.card (Leaves (quotient G (originalCut G S)))≤4 :=
  pattern_leaf_bound_of_site_bound G S hG 4 (by omega) hS

end ExactPath.FourLeafPattern
