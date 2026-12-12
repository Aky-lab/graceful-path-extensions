import ExactPath.OrderedAsymptoticSeeds

/-! # One fixed stub vector for all actual ordered minor components -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentAbsorption ComponentSubdivision ComponentMinorPattern Filter
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree)
  [Fintype (quotient G (originalCut G S)).edgeSet]
  (D : Data (quotient G (originalCut G S))) (eta : ℝ)
  (N : FourLeafPattern.NormalizedBad G S)

 theorem ordered_varying_seeds_eventually_alpha (heta : 0≤1+eta)
    (ih : SmallerOrdered G S eta) (hord : OrderedBad G S hG D N eta) (O : Orientation G) :
    ∀ᶠ i in atTop,∀c : Component G N.majorCut,
      (actualSites G N.majorCut (originalCut G S) c).Nonempty →
        Alpha (seedGraph G N.majorCut O (N.counts i) c) := by
  classical
  apply Filter.eventually_all.mpr
  intro c
  by_cases hc : (actualSites G N.majorCut (originalCut G S) c).Nonempty
  · exact (ordered_varying_seed_eventually_alpha G S hG D eta N heta ih hord O c hc).mono
      (fun _ h _ => h)
  · exact Filter.Eventually.of_forall (fun _ h => (hc h).elim)

/-- Varying components use the actual ordered smaller-site theorem; fixed
components use the independent constant Kotzig stub theorem. -/
theorem exists_ordered_stubbed_seeds (heta : 0≤1+eta)
    (ih : SmallerOrdered G S eta) (hord : OrderedBad G S hG D N eta)
    (O : Orientation G) (mark : ∀c : Component G N.majorCut,Fiber G N.majorCut c) :
    ∃q : Component G N.majorCut → ℕ,∃B : ℕ,
      (∀c,q c≤B) ∧
      (∀c,(actualSites G N.majorCut (originalCut G S) c).Nonempty → q c=0) ∧
      (∀ᶠ i in atTop,∀c : Component G N.majorCut,
        Alpha (pendantGraph (seedGraph G N.majorCut O (N.counts i) c) (.inl (mark c)) (q c))) := by
  classical
  letI : Fintype (Component G N.majorCut) := Fintype.ofFinite _
  have hex : ∀c : Component G N.majorCut,∃q : ℕ,
      ((actualSites G N.majorCut (originalCut G S) c).Nonempty → q=0) ∧
      (¬(actualSites G N.majorCut (originalCut G S) c).Nonempty →
        ∀i,Alpha (pendantGraph (seedGraph G N.majorCut O (N.counts i) c) (.inl (mark c)) q)) := by
    intro c
    by_cases hc : (actualSites G N.majorCut (originalCut G S) c).Nonempty
    · exact ⟨0,fun _ => rfl,fun hn => (hn hc).elim⟩
    · obtain ⟨q,_,hq⟩ := FourLeafPattern.exists_fixed_seed_stub G S hG N O c hc (mark c)
      exact ⟨q,fun h => (hc h).elim,fun _ => hq⟩
  choose q hq using hex
  refine ⟨q,Finset.univ.sup q,fun c => Finset.le_sup (Finset.mem_univ c),fun c => (hq c).1,?_⟩
  filter_upwards [ordered_varying_seeds_eventually_alpha G S hG D eta N heta ih hord O] with i hi
  intro c
  by_cases hc : (actualSites G N.majorCut (originalCut G S) c).Nonempty
  · rw [(hq c).1 hc]
    exact (alpha_iso_iff (pendantZeroIso _ (.inl (mark c)))).mpr (hi c hc)
  · exact (hq c).2 hc i

end ExactPath.OrderedPattern
