import ExactPath.ValleyPatternMinorSeeds
import ExactPath.FourLeafPatternStubs

/-! # Uniform actual alpha seeds and bounded fixed stubs for valley patterns -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentMinorPattern ComponentAbsorption Filter
open FourLeafPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S) (D : NormalizedBad G S)
  (hadm : ∀ i,CountsAdmissible G S hG P (D.counts i))
attribute [local instance] Classical.propDecidable
variable (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet)
  (hH : H.IsTree) (Q : HostPattern H T), Nat.card T < Nat.card S →
  (valleyExceptions H T hH Q).Finite)

include hG P hadm ih
 theorem varying_seeds_eventually_alpha (O : Orientation G) :
    ∀ᶠ i in atTop,∀ c : Component G D.majorCut,
      (actualSites G D.majorCut (originalCut G S) c).Nonempty →
        Alpha (seedGraph G D.majorCut O (D.counts i) c) := by
  apply Filter.eventually_all.mpr
  intro c
  by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
  · have hh := eventually_seed_alpha_of_valley_induction G O D.majorCut (originalCut G S)
      D.majorCut_subset_sites (originalCut_subset G S) hG P c D.majorCut_nonempty hc
      (fun W _ H T hH Q hcard => ih W H T hH Q (by simpa only [originalCut_card] using hcard))
      D.counts (fun i e he => D.zero_off_sites i e ((originalCut_mem G S e).not.mp he))
      (fun i => admissible_change_fintype _ _ _ P _ _ (hadm i))
      (fun e he => D.divergent e ((originalCut_mem G S e).mp he))
    exact hh.mono (fun i hi _ => hi)
  · exact Eventually.of_forall (fun _ h => (hc h).elim)

 theorem exists_uniform_stubbed_seeds (O : Orientation G)
    (mark : ∀ c : Component G D.majorCut,Fiber G D.majorCut c) :
    ∃ q : Component G D.majorCut → ℕ,∃ B : ℕ,
      (∀ c,q c≤B) ∧
      (∀ c,(actualSites G D.majorCut (originalCut G S) c).Nonempty → q c=0) ∧
      (∀ᶠ i in atTop,∀ c : Component G D.majorCut,
        Alpha (pendantGraph (seedGraph G D.majorCut O (D.counts i) c) (.inl (mark c)) (q c))) := by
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
  filter_upwards [varying_seeds_eventually_alpha G S hG P D hadm ih O] with i hi
  intro c
  by_cases hc : (actualSites G D.majorCut (originalCut G S) c).Nonempty
  · rw [(hq c).1 hc]
    exact (alpha_iso_iff (pendantZeroIso _ (.inl (mark c)))).mpr (hi c hc)
  · exact (hq c).2 hc i

end ExactPath.ValleyPattern
