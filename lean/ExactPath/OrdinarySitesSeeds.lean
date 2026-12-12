import ExactPath.FourLeafPatternTheorem
import ExactPath.ComponentMinorSiteCounts

/-! # Alpha minor seeds justified by the completed four-site theorem -/
noncomputable section
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  FourLeafPattern Filter
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)

include hG in
theorem minor_site_count_bound (c : Component G D.majorCut) :
    Nat.card (actualSites G D.majorCut (originalCut G S) c)+Nat.card D.majorCut≤Nat.card S := by
  simpa only [originalCut_card] using
    actualSites_card_add_major_le G D.majorCut (originalCut G S) D.majorCut_subset_sites
      (originalCut_subset G S) hG c

theorem major_site_count_pos : 0<Nat.card D.majorCut := by
  obtain ⟨e,he⟩ := D.majorCut_nonempty
  letI : Nonempty D.majorCut := ⟨⟨e,he⟩⟩
  exact Nat.card_pos

include hG in
theorem five_site_minor_bound (hS : Nat.card S≤5) (c : Component G D.majorCut) :
    Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4 := by
  have := minor_site_count_bound G S hG D c
  have := major_site_count_pos G S D
  omega

include hG in
theorem six_site_multiple_major_minor_bound (hS : Nat.card S≤6)
    (hmajor : 2≤Nat.card D.majorCut) (c : Component G D.majorCut) :
    Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4 := by
  have := minor_site_count_bound G S hG D c
  omega

include hG in
theorem eventually_four_site_seed_alpha (O : Orientation G) (c : Component G D.majorCut)
    (hminor : Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4)
    (hne : (actualSites G D.majorCut (originalCut G S) c).Nonempty) :
    ∀ᶠ t in atTop,Alpha (seedGraph G D.majorCut O (D.counts t) c) := by
  have hf := four_site_alpha_exceptions_finite (componentGraph G D.majorCut c)
    (actualSites G D.majorCut (originalCut G S) c)
    (componentGraph_isTree G D.majorCut hG.isAcyclic c) hminor
  obtain ⟨e,he⟩ := hne
  have hs : seedEdge G D.majorCut c e∈S := (originalCut_mem G S _).mp he
  have ha := eventually_alpha_of_finite_exceptions (componentGraph G D.majorCut c)
    (actualSites G D.majorCut (originalCut G S) c) hf
    (fun t f => D.counts t (seedEdge G D.majorCut c f))
    (fun t f hn => D.zero_off_sites t _ ((originalCut_mem G S _).not.mp hn)) e
    (D.divergent _ hs)
  filter_upwards [ha] with t ht
  exact (alpha_iso_iff (orientationIso _ (seedOrientation G D.majorCut O c)
    (canonicalOrientation _) (fun f => D.counts t (seedEdge G D.majorCut c f)))).mpr ht

include hG in
theorem eventually_all_four_site_seeds_alpha (O : Orientation G)
    (hminor : ∀ c,Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4) :
    ∀ᶠ t in atTop,∀ c,(actualSites G D.majorCut (originalCut G S) c).Nonempty →
      Alpha (seedGraph G D.majorCut O (D.counts t) c) := by
  classical
  apply Filter.eventually_all.mpr
  intro c
  by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
  · exact (eventually_four_site_seed_alpha G S hG D O c (hminor c) hc).mono (fun _ h _ => h)
  · exact Filter.Eventually.of_forall (fun _ h => (hc h).elim)

include hG in
/-- Fixed components take constant actual stubs, while all varying components
use the established four-site alpha theorem. No ordinary-graceful induction
hypothesis is incorrectly promoted to an alpha hypothesis. -/
theorem exists_four_site_prepared_seeds (O : Orientation G)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (hminor : ∀ c,Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4) :
    ∃ q : Component G D.majorCut → ℕ,∃ B : ℕ,(∀ c,q c≤B) ∧
      (∀ᶠ t in atTop,∀ c,Alpha (preparedGraph G S D O mark q t c)) := by
  classical
  letI : Fintype (Component G D.majorCut) := Fintype.ofFinite _
  have hex : ∀ c : Component G D.majorCut,∃ q : ℕ,
      ((actualSites G D.majorCut (originalCut G S) c).Nonempty → q=0) ∧
      (¬(actualSites G D.majorCut (originalCut G S) c).Nonempty →
        ∀ t,Alpha (pendantGraph (seedGraph G D.majorCut O (D.counts t) c) (.inl (mark c)) q)) := by
    intro c
    by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
    · exact ⟨0,fun _ => rfl,fun hn => (hn hc).elim⟩
    · obtain ⟨q,_,hq⟩ := exists_fixed_seed_stub G S hG D O c hc (mark c)
      exact ⟨q,fun h => (hc h).elim,fun _ => hq⟩
  choose q hq using hex
  refine ⟨q,Finset.univ.sup q,fun c => Finset.le_sup (Finset.mem_univ c),?_⟩
  filter_upwards [eventually_all_four_site_seeds_alpha G S hG D O hminor] with t ht
  intro c
  change Alpha (pendantGraph _ _ _)
  by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
  · rw [(hq c).1 hc]
    exact (alpha_iso_iff (pendantZeroIso _ (.inl (mark c)))).mpr (ht c hc)
  · exact (hq c).2 hc t

end ExactPath.OrdinarySites
