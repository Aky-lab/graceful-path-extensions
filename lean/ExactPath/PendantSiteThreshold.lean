import ExactPath.PendantSiteHost

/-! Alpha labeling of any fixed family of at most four positive pendant paths.
The target retains the original vertices, a distinct tip at every named site,
and precisely `L i - 1` interior vertices on its pendant edge. -/
namespace ExactPath.PendantSites
open scoped BigOperators
variable {V I : Type} (G : SimpleGraph V) (parent : I → V)

noncomputable def counts (L : I → ℕ) : (host G parent).edgeSet → ℕ :=
  fun e => match (edgeEquiv G parent).symm e with
    | .inl _ => 0
    | .inr i => L i-1

@[simp] theorem counts_edge (L : I → ℕ) (x : Edge (I:=I) G) :
    counts G parent L (edge G parent x) = match x with
      | .inl _ => 0
      | .inr i => L i-1 := by
  change (match (edgeEquiv G parent).symm ((edgeEquiv G parent) x) with
    | .inl _ => 0 | .inr i => L i-1) = _
  rw [Equiv.symm_apply_apply]

noncomputable def positiveGraph (L : I → ℕ) :=
  ComponentSubdivision.graph (host G parent)
    (ComponentSubdivision.canonicalOrientation (host G parent)) (counts G parent L)

def sites : Set (host G parent).edgeSet := Set.range (fun i => edge G parent (.inr i))

 theorem sites_card [Finite I] : Nat.card (sites G parent)=Nat.card I := by
  apply Nat.card_congr
  exact (Equiv.ofInjective (fun i=>edge G parent (.inr i)) (by
    intro i j h
    have hh := (edgeEquiv G parent).injective h
    exact Sum.inr.inj hh)).symm

 theorem counts_support (L : I → ℕ) :
    ∀ e,e∉sites G parent → counts G parent L e=0 := by
  intro e he
  obtain ⟨x,rfl⟩ := (edgeEquiv G parent).surjective e
  change edge G parent x ∉ sites G parent at he
  cases x with
  | inl x => exact counts_edge G parent L (.inl x)
  | inr i => exact False.elim (he ⟨i,rfl⟩)

 theorem counts_sum [Fintype I] [Fintype (host G parent).edgeSet]
    [Finite V] (L : I → ℕ) :
    (∑ e,counts G parent L e)=∑ i,(L i-1) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  rw [← (edgeEquiv G parent).sum_comp]
  simp only [Fintype.sum_sum_type]
  have he (x : Edge (I:=I) G) :
      counts G parent L ((edgeEquiv G parent) x)=
        match x with | .inl _ => 0 | .inr i => L i-1 := counts_edge G parent L x
  simp only [he,Finset.sum_const_zero,zero_add]

 theorem positive_pendant_threshold [Finite V] [Fintype I]
    (hG : G.IsTree) (hI : Nat.card I≤4) :
    ∃ N : ℕ,∀ L : I → ℕ,(∀ i,0<L i) → N≤∑ i,L i →
      Alpha (positiveGraph G parent L) := by
  classical
  letI : Fintype (host G parent).edgeSet := Fintype.ofFinite _
  have hH := host_isTree G parent hG
  have hS : Nat.card (sites G parent)≤4 := by rw [sites_card];exact hI
  obtain ⟨N,hN⟩ := FourLeafPattern.total_length_threshold (host G parent)
    (sites G parent) hH (FourLeafPattern.four_site_pattern_bound _ _ hH hS)
  refine ⟨N+Fintype.card I,?_⟩
  intro L hL htotal
  apply hN (counts G parent L) (counts_support G parent L)
  rw [counts_sum]
  have hs : (∑ i,L i)=(∑ i,(L i-1))+Fintype.card I := by
    have hi : L=fun i=>(L i-1)+1 := by funext i;have := hL i;omega
    conv_lhs => rw [hi]
    rw [Finset.sum_add_distrib]
    simp
  omega

end ExactPath.PendantSites
