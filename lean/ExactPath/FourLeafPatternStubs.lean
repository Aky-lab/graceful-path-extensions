import ExactPath.FourLeafPatternSeeds

/-! # Constant stub preparation for every actual component seed -/
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  TreeBranchPattern Filter Asymptotics
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)

include hG in
/-- All actual components receive fixed stubs at their actual old ports.
Varying minor components need no stub; fixed components receive a constant
Kotzig tail. Every prepared seed is alpha on one common final tail. -/
theorem exists_uniform_stubbed_seeds (O : Orientation G)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      Nat.card (Leaves (quotient H (originalCut H T)))≤4 →
      (alphaExceptions H (canonicalOrientation H) T).Finite) :
    ∃ q : Component G D.majorCut → ℕ,∃ B : ℕ,
      (∀ c,q c≤B) ∧
      (∀ c,(actualSites G D.majorCut (originalCut G S) c).Nonempty → q c=0) ∧
      (∀ᶠ i in atTop,∀ c : Component G D.majorCut,
        Alpha (pendantGraph (seedGraph G D.majorCut O (D.counts i) c) (.inl (mark c)) (q c))) := by
  classical
  letI : Fintype (Component G D.majorCut) := Fintype.ofFinite _
  have hex : ∀ c : Component G D.majorCut,∃ q : ℕ,
      ((actualSites G D.majorCut (originalCut G S) c).Nonempty → q=0) ∧
      (¬(actualSites G D.majorCut (originalCut G S) c).Nonempty →
        ∀ i,Alpha (pendantGraph (seedGraph G D.majorCut O (D.counts i) c) (.inl (mark c)) q)) := by
    intro c
    by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
    · exact ⟨0,fun _ => rfl,fun hn => (hn hc).elim⟩
    · obtain ⟨q,_,hq⟩ := exists_fixed_seed_stub G S hG D O c hc (mark c)
      exact ⟨q,fun h => (hc h).elim,fun _ => hq⟩
  choose q hq using hex
  refine ⟨q,Finset.univ.sup q,fun c => Finset.le_sup (Finset.mem_univ c),fun c => (hq c).1,?_⟩
  filter_upwards [varying_seeds_eventually_alpha G S hG D O hpattern ih] with i hi
  intro c
  by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
  · rw [(hq c).1 hc]
    exact (alpha_iso_iff (pendantZeroIso _ (.inl (mark c)))).mpr (hi c hc)
  · exact (hq c).2 hc i

end ExactPath.FourLeafPattern
