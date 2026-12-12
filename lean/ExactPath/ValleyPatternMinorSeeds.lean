import ExactPath.ValleyPatternMinorCounts
import ExactPath.FourLeafPatternSeeds

/-! # Constrained smaller-site induction yields actual alpha seed graphs -/
namespace ExactPath.ValleyPattern
open ComponentQuotient ComponentSubdivision ComponentMinorPattern ComponentAbsorption Filter
universe u

 theorem eventually_alpha_of_finite_valley_exceptions {W : Type u} [Finite W]
    (H : SimpleGraph W) (T : Set H.edgeSet) (hH : H.IsTree) (P : HostPattern H T)
    (hfinite : (valleyExceptions H T hH P).Finite)
    (x : ℕ → H.edgeSet → ℕ) (hsupport : ∀ i e,e ∉ T → x i e=0)
    (hadm : ∀ i,CountsAdmissible H T hH P (x i))
    (e : H.edgeSet) (hdiv : Tendsto (fun i => x i e) atTop atTop) :
    ∀ᶠ i in atTop,Alpha (graph H (canonicalOrientation H) (x i)) := by
  obtain ⟨N,hN⟩ := (hfinite.image (fun m => m e)).bddAbove
  filter_upwards [(tendsto_atTop.mp hdiv) (N+1)] with i hi
  by_contra hn
  have hm : x i ∈ valleyExceptions H T hH P := ⟨⟨hsupport i,hn⟩,hadm i⟩
  have hle : x i e ≤ N := hN ⟨x i,hm,rfl⟩
  omega

variable {V : Type u} [Fintype V] (G : SimpleGraph V) (O : Orientation G)
  (F K : Set (Sym2 V)) (hFK : F ⊆ K) (hK : K ⊆ G.edgeSet) (hT : G.IsTree)
  (P : LeafSpine (quotient G K)) (c : Component G F)
attribute [local instance] Classical.propDecidable

include hFK in
 theorem eventually_seed_alpha_of_valley_induction
    (hF : F.Nonempty) (hlocal : (actualSites G F K c).Nonempty)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet)
      (hH : H.IsTree) (Q : HostPattern H T), Nat.card T < Nat.card K →
      (valleyExceptions H T hH Q).Finite)
    (x : ℕ → G.edgeSet → ℕ) (hsupport : ∀ i e,e.val ∉ K → x i e=0)
    (hadm : ∀ i,P.Admissible (quotient G K) (quotient_isTree G K hT hK)
      (quotientRawWeight G K hT.isAcyclic hK (physicalWeight G (x i))))
    (hdiv : ∀ e : G.edgeSet,e.val ∈ K → Tendsto (fun i => x i e) atTop atTop) :
    ∀ᶠ i in atTop,Alpha (seedGraph G F O (x i) c) := by
  obtain ⟨R,hR⟩ := exists_minor_counts_pattern G F K hFK hK hT c P hlocal
  have hfinite := ih _ (componentGraph G F c) (actualSites G F K c)
    (componentGraph_isTree G F hT.isAcyclic c) R
    (actualSites_card_lt G F K hK c hFK hT hF)
  obtain ⟨e,he⟩ := hlocal
  have ha := eventually_alpha_of_finite_valley_exceptions (componentGraph G F c)
    (actualSites G F K c) (componentGraph_isTree G F hT.isAcyclic c) R hfinite
    (fun i f => x i (seedEdge G F c f)) (fun i f hf => hsupport i (seedEdge G F c f) hf)
    (fun i => hR (x i) (hadm i)) e (hdiv (seedEdge G F c e) he)
  filter_upwards [ha] with i hi
  exact (alpha_iso_iff (orientationIso (componentGraph G F c) (seedOrientation G F O c)
    (canonicalOrientation _) (fun f => x i (seedEdge G F c f)))).mpr hi

end ExactPath.ValleyPattern
