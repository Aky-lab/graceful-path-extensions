import ExactPath.ValleyPatternSurvivorGuards
import ExactPath.ValleyPatternAbsorptionClass
import ExactPath.ValleyPatternAdmissibilityCongr

/-! # Genuine constrained induction in the bounded-coordinate branch -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption Filter
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S)
  (D : SplitBad G S hG P)
attribute [local instance] Classical.propDecidable

 theorem SplitBad.fixed_zero_survivors :
    ∀ e ∈ D.survivors,fixedCount G D.fixedSites (D.counts 0) e=0 := by
  intro e he
  exact if_neg (fun hh => hh.2 he)

noncomputable def SplitBad.absorbedPattern :
    HostPattern (absorbedHost G (canonicalOrientation G) D.fixedSites (D.counts 0))
      (remainingSites G (canonicalOrientation G) (fixedCount G D.fixedSites (D.counts 0)) hG D.survivors) :=
  (D.survivorPattern G S hG P).absorb G (canonicalOrientation G)
    (fixedCount G D.fixedSites (D.counts 0)) hG D.survivors (D.fixed_zero_survivors G S hG P)

 theorem SplitBad.absorbed_admissible (i : ℕ) :
    CountsAdmissible (absorbedHost G (canonicalOrientation G) D.fixedSites (D.counts 0))
      (remainingSites G (canonicalOrientation G) (fixedCount G D.fixedSites (D.counts 0)) hG D.survivors)
      (absorbedHost_isTree G (canonicalOrientation G) D.fixedSites (D.counts 0) hG)
      (D.absorbedPattern G S hG P)
      (freshCount G (canonicalOrientation G) (fixedCount G D.fixedSites (D.counts 0))
        (residualCount G D.fixedSites (D.counts i)) hG) := by
  apply LeafSpine.absorb_admissible
  apply CountsAdmissible.congr G D.survivors hG (D.survivorPattern G S hG P) (D.counts i)
  · intro e he
    exact (if_neg (fun hh => hh.2 he)).symm
  · exact D.survivorPattern_admissible G S hG P i

/-- The actual new host has infinitely many constrained bad subdivisions.
All source conditions and exact survivor lengths are derived above. -/
theorem SplitBad.absorbed_infinite :
    (valleyExceptions (absorbedHost G (canonicalOrientation G) D.fixedSites (D.counts 0))
      (remainingSites G (canonicalOrientation G) (fixedCount G D.fixedSites (D.counts 0)) hG D.survivors)
      (absorbedHost_isTree G (canonicalOrientation G) D.fixedSites (D.counts 0) hG)
      (D.absorbedPattern G S hG P)).Infinite := by
  let x := fun i => freshCount G (canonicalOrientation G) (fixedCount G D.fixedSites (D.counts 0))
    (residualCount G D.fixedSites (D.counts i)) hG
  have hx : Function.Injective x := absorbedSequence_injective G (canonicalOrientation G)
    D.fixedSites (D.counts 0) hG D.counts D.injective
    (fun i e he => D.fixed_on_fixedSites e he i)
  apply (Set.infinite_range_of_injective hx).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨?_,D.absorbed_admissible G S hG P i⟩
  have hb := fixedSlice_mapsTo G (canonicalOrientation G) S D.fixedSites (D.counts 0) hG
    ⟨D.bad i,fun e he => D.fixed_on_fixedSites e he i⟩
  simpa only [absorbedSites,D.remaining_eq_survivors] using hb

/-- A strict-site constrained induction hypothesis excludes every nonempty
bounded block, by applying it to the actual constructed absorbed host. -/
theorem SplitBad.fixedSites_empty_of_induction
    (ih : ∀ (W : Type) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet)
      (hH : H.IsTree) (Q : HostPattern H T), Nat.card T < Nat.card S →
      (valleyExceptions H T hH Q).Finite) : D.fixedSites=∅ := by
  by_contra hn
  have hne := Set.nonempty_iff_ne_empty.mpr hn
  have hc := absorbedSites_card_lt G (canonicalOrientation G) S D.fixedSites (D.counts 0) hG
    D.fixedSites_subset hne
  rw [absorbedSites,D.remaining_eq_survivors] at hc
  exact D.absorbed_infinite G S hG P (ih _ _ _ _ (D.absorbedPattern G S hG P) hc)

end ExactPath.ValleyPattern
