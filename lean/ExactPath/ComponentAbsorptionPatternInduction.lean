import ExactPath.ComponentAbsorptionPatternLeaves
import ExactPath.ComponentAbsorptionInduction

/-! # The bounded-coordinate induction step with the actual pattern bound -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision ComponentQuotient TreeBranchPattern Filter
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (S : Set G.edgeSet) (hG : G.IsTree) (k : ℕ)
  (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤k)
  (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
    H.IsTree → Nat.card T<Nat.card S →
    Nat.card (Leaves (quotient H (originalCut H T)))≤k →
    (alphaExceptions H (canonicalOrientation H) T).Finite)

include hG hpattern ih in
/-- Fixed-coordinate absorption preserves an arbitrary pattern leaf bound and
strictly lowers site count. Thus the genuine pattern-restricted induction
hypothesis applies to the actual fixed host, with no new leaf assumption. -/
theorem fixedSlice_finite_of_pattern_induction (B : Set G.edgeSet) (a : G.edgeSet → ℕ)
    (hBS : B ⊆ S) (hB : B.Nonempty) : (fixedSlice G O S B a).Finite := by
  apply fixedSlice_finite G O S B a hG
  apply ih _ (absorbedHost G O B a) (absorbedSites G O S B a hG)
    (absorbedHost_isTree G O B a hG) (absorbedSites_card_lt G O S B a hG hBS hB)
  exact (absorbed_pattern_leaves_le G O (fixedCount G B a) hG (S \ B) S
    (fixedCount_zero_remaining G B a S) (fun _ h => h.1)).trans hpattern

include hG hpattern ih in
 theorem pattern_exception_sequence_not_fixed (x : ℕ → G.edgeSet → ℕ)
    (hx : Function.Injective x) (hbad : ∀ i,x i ∈ alphaExceptions G O S)
    (e : G.edgeSet) (he : e ∈ S) : ¬(∀ i,x i e=x 0 e) := by
  intro hfixed
  have hsmall := fixedSlice_finite_of_pattern_induction G O S hG k hpattern ih {e}
    (fun _ => x 0 e) (Set.singleton_subset_iff.mpr he) (Set.singleton_nonempty e)
  have hrange : (Set.range x).Finite := hsmall.subset (by
    rintro m ⟨i,rfl⟩
    refine ⟨hbad i,?_⟩
    intro f hf
    have hfe : f=e := hf
    subst f
    exact hfixed i)
  exact Set.infinite_range_of_injective hx hrange

include hG hpattern ih in
/-- For the four-leaf theorem use `k = 4`. Every hypothetical infinite
exception set contains a decorated all-divergent sequence; all bounded
coordinates have already been eliminated by exact graph induction. -/
theorem pattern_infinite_exceptions_divergent_sequence {C : Type*} [Finite C]
    (c : (G.edgeSet → ℕ) → C) (hbad : (alphaExceptions G O S).Infinite) :
    ∃ x : ℕ → G.edgeSet → ℕ,Function.Injective x ∧
      (∀ i,x i ∈ alphaExceptions G O S) ∧
      (∃ a,∀ i,c (x i)=a) ∧
      (∀ e ∈ S,Tendsto (fun i => x i e) atTop atTop) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨x,hx,hb,hc,hs,_,_⟩ :=
    SubdivisionSubsequence.infinite_set_extraction (alphaExceptions G O S) hbad c
  refine ⟨x,hx,hb,hc,?_⟩
  intro e he
  exact (hs e).resolve_left
    (pattern_exception_sequence_not_fixed G O S hG k hpattern ih x hx hb e he)

end ExactPath.ComponentAbsorption
