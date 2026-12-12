import ExactPath.ComponentMinorPatternLeaves
import ExactPath.ComponentAbsorptionExceptions
import ExactPath.SubdivisionSubsequence

/-! # Actual eventual alpha seeds from the smaller-pattern induction hypothesis -/
namespace ExactPath.ComponentMinorPattern
open ComponentSubdivision ComponentQuotient TreeBranchPattern ComponentAbsorption Filter
universe u

/-- A divergent actual site eventually escapes every finite exceptional set. -/
theorem eventually_alpha_of_finite_exceptions {W : Type u} (H : SimpleGraph W)
    (T : Set H.edgeSet) (hfinite : (alphaExceptions H (canonicalOrientation H) T).Finite)
    (x : ℕ → H.edgeSet → ℕ) (hsupport : ∀ i e,e ∉ T → x i e=0)
    (e : H.edgeSet) (hdiv : Tendsto (fun i => x i e) atTop atTop) :
    ∀ᶠ i in atTop,Alpha (graph H (canonicalOrientation H) (x i)) := by
  obtain ⟨N,hN⟩ := (hfinite.image (fun m => m e)).bddAbove
  filter_upwards [(tendsto_atTop.mp hdiv) (N+1)] with i hi
  by_contra hn
  have hm : x i ∈ alphaExceptions H (canonicalOrientation H) T := ⟨hsupport i,hn⟩
  have hle : x i e≤N := hN ⟨x i,hm,rfl⟩
  omega

variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (F K : Set (Sym2 V)) (hFK : F ⊆ K) (hG : G.IsTree) (hK : K ⊆ G.edgeSet)
  (c : Component G F) (k : ℕ)

include hFK hG hK in
/-- For a component with at least one varying minor site, the actual minor
seed is eventually alpha by strict-site induction. Its source presentation,
site cardinality, and inherited leaf bound are all derived internally. Fixed
components requiring a constant major stub are intentionally handled separately. -/
theorem eventually_seed_alpha_of_pattern_induction
    (hF : F.Nonempty) (hlocal : (actualSites G F K c).Nonempty)
    (hpattern : Nat.card (Leaves (quotient G K))≤k)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card K →
      Nat.card (Leaves (quotient H (originalCut H T)))≤k →
      (alphaExceptions H (canonicalOrientation H) T).Finite)
    (x : ℕ → G.edgeSet → ℕ) (hsupport : ∀ i e,e.val ∉ K → x i e=0)
    (hdiv : ∀ e : G.edgeSet,e.val ∈ K → Tendsto (fun i => x i e) atTop atTop) :
    ∀ᶠ i in atTop,Alpha (seedGraph G F O (x i) c) := by
  have hfinite := ih _ (componentGraph G F c) (actualSites G F K c)
    (componentGraph_isTree G F hG.isAcyclic c)
    (actualSites_card_lt G F K hK c hFK hG hF)
    ((local_pattern_leaves_le G F K hK c hFK hG).trans hpattern)
  obtain ⟨e,he⟩ := hlocal
  have hsel : (seedEdge G F c e).val ∈ K := he
  have hlocalSupport : ∀ i f,f ∉ actualSites G F K c → x i (seedEdge G F c f)=0 := by
    intro i f hf
    exact hsupport i (seedEdge G F c f) hf
  have ha := eventually_alpha_of_finite_exceptions (componentGraph G F c)
    (actualSites G F K c) hfinite (fun i f => x i (seedEdge G F c f))
    hlocalSupport e (hdiv (seedEdge G F c e) hsel)
  filter_upwards [ha] with i hi
  exact (alpha_iso_iff (orientationIso (componentGraph G F c) (seedOrientation G F O c)
    (canonicalOrientation _) (fun f => x i (seedEdge G F c f)))).mpr hi

include hFK hG hK in
/-- The actual varying minor components can all be alpha labeled on one common
final tail of the sequence, since there are only finitely many components. -/
theorem eventually_all_varying_seeds_alpha
    (hF : F.Nonempty) (hpattern : Nat.card (Leaves (quotient G K))≤k)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card K →
      Nat.card (Leaves (quotient H (originalCut H T)))≤k →
      (alphaExceptions H (canonicalOrientation H) T).Finite)
    (x : ℕ → G.edgeSet → ℕ) (hsupport : ∀ i e,e.val ∉ K → x i e=0)
    (hdiv : ∀ e : G.edgeSet,e.val ∈ K → Tendsto (fun i => x i e) atTop atTop) :
    ∀ᶠ i in atTop,∀ c : Component G F,(actualSites G F K c).Nonempty →
      Alpha (seedGraph G F O (x i) c) := by
  classical
  apply Filter.eventually_all.mpr
  intro c
  by_cases hc : (actualSites G F K c).Nonempty
  · exact (eventually_seed_alpha_of_pattern_induction G O F K hFK hG hK c k hF hc
      hpattern ih x hsupport hdiv).mono (fun _ h _ => h)
  · exact Filter.Eventually.of_forall (fun _ h => (hc h).elim)

end ExactPath.ComponentMinorPattern
