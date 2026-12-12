import ExactPath.ValleyPatternMajorAllocation
import ExactPath.ValleyPatternUniformSeeds
import ExactPath.FourLeafPatternWholeHost

/-! # Return from the derived valley decomposition to the exact original graph -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentAbsorption FourLeafPattern Filter
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet) (hG : G.IsTree) (P : HostPattern G S)
  (D : NormalizedBad G S) (hadm : ∀i,CountsAdmissible G S hG P (D.counts i))

include hadm in
/-- An all-divergent constrained exceptional sequence is impossible. The
actual positive-limit source, its quotient labels, all minor labels and fixed
stubs, exact corrected sizes and final original-vertex-preserving graph
transport are constructed, using only the legitimate smaller-site induction. -/
theorem normalizedBad_impossible
    (ih : ∀ (W : Type) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet)
      (hH : H.IsTree) (Q : HostPattern H T),Nat.card T<Nat.card S →
      (valleyExceptions H T hH Q).Finite) : False := by
  classical
  letI : Fintype (Component G D.majorCut) := Fintype.ofFinite _
  obtain ⟨C,c,hc,halloc⟩ := exists_valley_actualAllocation G S hG D P hadm
  let mark := actualStubMark G S D C c hc
  obtain ⟨q,B,hq,_,ha⟩ := exists_uniform_stubbed_seeds G S hG P D hadm ih C.orientation mark
  obtain ⟨A⟩ := halloc q B
  have hlift := eventually_prepared_lift G S D C c hc hG mark q B hq ha A
  have hsource : ∀ᶠ t in atTop,Alpha (actualStubSource G S D C c hc q t) := by
    filter_upwards [hlift] with t ht
    have he : (fun i => pendantGraph (seedGraph G D.majorCut C.orientation (D.counts t) i)
      (DecoratedStub.stubMark C.encoding c hc (SeedVertex G D.majorCut (D.counts t))
        (fun e=>Sum.inl (C.parentPort e)) (fun e=>Sum.inl (C.childPort e)) i) (q i)) =
      preparedGraph G S D C.orientation (actualStubMark G S D C c hc) q t := by
      funext i
      rw [actualStubMark_old]
      rfl
    unfold actualStubSource
    rw [he]
    exact ht _ _
  obtain ⟨t,ht,hpos⟩ := (hsource.and (eventually_positive_residual G S D C c q)).exists
  exact (D.bad t).2 ((alpha_iso_iff (actualStubAssemblyIso G S D C c hc hG q t hpos)).mp ht)

end ExactPath.ValleyPattern
