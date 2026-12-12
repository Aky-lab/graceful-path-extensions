import ExactPath.OrdinaryFiveSites

/-! # One-major preparation with an ordinary side and an alpha side -/
noncomputable section
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  FourLeafPattern Filter
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (D : NormalizedBad G S)

theorem eventually_graceful_of_finite_exceptions {W : Type} (H : SimpleGraph W)
    (T : Set H.edgeSet) (hf : (gracefulExceptions H (canonicalOrientation H) T).Finite)
    (x : ℕ → H.edgeSet → ℕ) (hs : ∀ t e,e∉T → x t e=0)
    (e : H.edgeSet) (hd : Tendsto (fun t => x t e) atTop atTop) :
    ∀ᶠ t in atTop,Graceful (graph H (canonicalOrientation H) (x t)) := by
  obtain ⟨N,hN⟩ := (hf.image (fun m => m e)).bddAbove
  filter_upwards [(tendsto_atTop.mp hd) (N+1)] with t ht
  by_contra hn
  have hm : x t∈gracefulExceptions H (canonicalOrientation H) T := ⟨hs t,hn⟩
  have hle : x t e≤N := hN ⟨x t,hm,rfl⟩
  omega

include hG in
theorem eventually_five_site_seed_graceful (O : Orientation G) (c : Component G D.majorCut)
    (hminor : Nat.card (actualSites G D.majorCut (originalCut G S) c)≤5)
    (hne : (actualSites G D.majorCut (originalCut G S) c).Nonempty) :
    ∀ᶠ t in atTop,Graceful (seedGraph G D.majorCut O (D.counts t) c) := by
  have hf := five_site_graceful_exceptions_finite (componentGraph G D.majorCut c)
    (actualSites G D.majorCut (originalCut G S) c)
    (componentGraph_isTree G D.majorCut hG.isAcyclic c) hminor
  obtain ⟨e,he⟩ := hne
  have hs : seedEdge G D.majorCut c e∈S := (originalCut_mem G S _).mp he
  have ha := eventually_graceful_of_finite_exceptions (componentGraph G D.majorCut c)
    (actualSites G D.majorCut (originalCut G S) c) hf
    (fun t f => D.counts t (seedEdge G D.majorCut c f))
    (fun t f hn => D.zero_off_sites t _ ((originalCut_mem G S _).not.mp hn)) e
    (D.divergent _ hs)
  filter_upwards [ha] with t ht
  exact (graceful_iso_iff (orientationIso _ (seedOrientation G D.majorCut O c)
    (canonicalOrientation _) (fun f => D.counts t (seedEdge G D.majorCut c f)))).mpr ht

include hG in
theorem exists_mixed_prepared_seeds (O : Orientation G)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c)
    (hminor : ∀ c,Nat.card (actualSites G D.majorCut (originalCut G S) c)≤5) :
    ∃ q : Component G D.majorCut → ℕ,∃ B : ℕ,(∀ c,q c≤B) ∧
      (∀ᶠ t in atTop,(∀ c,Graceful (preparedGraph G S D O mark q t c)) ∧
        ∀ c,Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4 →
          Alpha (preparedGraph G S D O mark q t c)) := by
  classical
  letI : Fintype (Component G D.majorCut) := Fintype.ofFinite _
  have hg : ∀ᶠ t in atTop,∀ c,
      (actualSites G D.majorCut (originalCut G S) c).Nonempty →
      Graceful (seedGraph G D.majorCut O (D.counts t) c) := by
    apply Filter.eventually_all.mpr
    intro c
    by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
    · exact (eventually_five_site_seed_graceful G S hG D O c (hminor c) hc).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ h => (hc h).elim)
  have ha : ∀ᶠ t in atTop,∀ c,
      Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4 →
      (actualSites G D.majorCut (originalCut G S) c).Nonempty →
      Alpha (seedGraph G D.majorCut O (D.counts t) c) := by
    apply Filter.eventually_all.mpr
    intro c
    by_cases hcard : Nat.card (actualSites G D.majorCut (originalCut G S) c)≤4
    · by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
      · exact (eventually_four_site_seed_alpha G S hG D O c hcard hc).mono (fun _ h _ _ => h)
      · exact Filter.Eventually.of_forall (fun _ _ h => (hc h).elim)
    · exact Filter.Eventually.of_forall (fun _ h _ => (hcard h).elim)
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
  filter_upwards [hg,ha] with t hgt hat
  constructor
  · intro c
    change Graceful (pendantGraph _ _ _)
    by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
    · rw [(hq c).1 hc]
      exact (graceful_iso_iff (pendantZeroIso _ (.inl (mark c)))).mpr (hgt c hc)
    · exact ((hq c).2 hc t).graceful
  · intro c hcard
    change Alpha (pendantGraph _ _ _)
    by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
    · rw [(hq c).1 hc]
      exact (alpha_iso_iff (pendantZeroIso _ (.inl (mark c)))).mpr (hat c hcard hc)
    · exact (hq c).2 hc t

end ExactPath.OrdinarySites
