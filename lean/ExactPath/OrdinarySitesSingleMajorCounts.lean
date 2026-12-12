import ExactPath.OrdinarySitesSeeds

/-! # The actual two components of a single major connector -/
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern FourLeafPattern
open scoped BigOperators
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)
  [Fintype (Component G D.majorCut)] (P : Cut G D.majorCut) (central : P.Major)
  (hmajor : Nat.card D.majorCut=1)

include hmajor in
theorem single_major_unique (e : P.Major) : e=central := by
  have hc : Nat.card P.Major=1 := (Nat.card_congr P.majorEquiv).trans hmajor
  exact (Nat.card_eq_one_iff_unique.mp hc).1.elim e central

include hmajor in
theorem single_major_components (c : Component G D.majorCut) : c=P.root ∨ c=central.val := by
  by_cases hc : c=P.root
  · exact Or.inl hc
  · exact Or.inr (congrArg Subtype.val (single_major_unique G S D P central hmajor ⟨c,hc⟩))

include hG hmajor in
theorem single_major_side_count_sum :
    Nat.card (actualSites G D.majorCut (originalCut G S) P.root)+
      Nat.card (actualSites G D.majorCut (originalCut G S) central.val)+1=Nat.card S := by
  classical
  have he := sum_minor_card_add_major G D.majorCut (originalCut G S)
    D.majorCut_subset_sites (originalCut_subset G S) hG
  rw [originalCut_card,hmajor] at he
  have hu : (Finset.univ : Finset (Component G D.majorCut))={P.root,central.val} := by
    ext c
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact single_major_components G S D P central hmajor c
  rw [hu,Finset.sum_pair central.property.symm] at he
  exact he

include hG hmajor in
theorem single_major_has_alpha_side (hS : Nat.card S≤6) :
    Nat.card (actualSites G D.majorCut (originalCut G S) P.root)≤4 ∨
      Nat.card (actualSites G D.majorCut (originalCut G S) central.val)≤4 := by
  have := single_major_side_count_sum G S hG D P central hmajor
  omega

include hG hmajor in
theorem single_major_minor_bound (hS : Nat.card S≤6) (c : Component G D.majorCut) :
    Nat.card (actualSites G D.majorCut (originalCut G S) c)≤5 := by
  have := minor_site_count_bound G S hG D c
  omega

end ExactPath.OrdinarySites
