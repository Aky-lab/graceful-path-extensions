import ExactPath.OrderedPatternAbsorbedMargins

/-! # The bounded-coordinate branch of ordered arbitrary-host induction -/
namespace ExactPath.OrderedPattern
open ComponentQuotient ComponentAbsorption ComponentSubdivision Filter
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (O : Orientation G) (S : Set G.edgeSet) (hG : G.IsTree)
  [Fintype (quotient G (originalCut G S)).edgeSet]
  (D : Data (quotient G (originalCut G S))) (eta : ℝ)

/-- Actual bad full-host count vectors satisfying the source's positive-length
relative-margin condition on the designated-edge pattern. -/
def orderedExceptions : Set (G.edgeSet → ℕ) :=
  {m | m ∈ alphaExceptions G O S ∧ D.RelativeMargin eta
    (patternValue G hG (originalCut G S) (originalCut_subset G S) (fun e => ((m e+1:ℕ):ℝ)))}

/-- The strict smaller-site induction hypothesis, with the actual hereditary
ordered datum and the same relative margin. -/
def SmallerOrdered : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (T : Set H.edgeSet) (hH : H.IsTree) [Fintype (quotient H (originalCut H T)).edgeSet]
    (A : Data (quotient H (originalCut H T))), Nat.card T<Nat.card S →
    (orderedExceptions H (canonicalOrientation H) T hH A eta).Finite

 theorem ordered_fixedSlice_finite (heta : 0≤1+eta)
    (ih : SmallerOrdered G S eta) (B : Set G.edgeSet) (a : G.edgeSet → ℕ)
    (hBS : B ⊆ S) (hB : B.Nonempty) :
    ({m | m ∈ orderedExceptions G O S hG D eta ∧ ∀e∈B,m e=a e} : Set (G.edgeSet → ℕ)).Finite := by
  classical
  have hH : (absorbedHost G O B a).IsTree := absorbedHost_isTree G O B a hG
  letI : Fintype (Vertex G (fixedCount G B a)) := Fintype.ofFinite _
  letI : Fintype (absorbedHost G O B a).edgeSet := Fintype.ofFinite _
  letI : Fintype (quotient (absorbedHost G O B a) (originalCut (absorbedHost G O B a) (absorbedSites G O S B a hG))).edgeSet := Fintype.ofFinite _
  let A : Data (quotient (absorbedHost G O B a) (originalCut (absorbedHost G O B a) (absorbedSites G O S B a hG))) :=
    boundedAbsorptionData G O (fixedCount G B a) hG S (S \ B) (fun _ h => h.1)
      (fixedCount_zero_remaining G B a S) D
  have hsmall := ih _ (absorbedHost G O B a) (absorbedSites G O S B a hG) hH A (absorbedSites_card_lt G O S B a hG hBS hB)
  apply Set.Finite.of_injOn (f := fun m =>
    freshCount G O (fixedCount G B a) (residualCount G B m) hG) ?_ ?_ hsmall
  · intro m hm
    refine ⟨fixedSlice_mapsTo G O S B a hG ⟨hm.1.1,hm.2⟩,?_⟩
    exact @boundedAbsorption_relativeMargin V _ G _ O (fixedCount G B a) hG (S \ B)
      (fixedCount_zero_remaining G B a S) S (fun _ h => h.1) _ D
      (inferInstanceAs (Fintype (quotient (absorbedHost G O B a) (originalCut (absorbedHost G O B a) (absorbedSites G O S B a hG))).edgeSet)) eta heta m
      (residualCount G B m) (by intro e he; simp only [residualCount,if_neg he.2]) hm.1.2
  · intro m hm n hn h
    exact fixedSlice_injOn G O S B a hG ⟨hm.1.1,hm.2⟩ ⟨hn.1.1,hn.2⟩ h

 theorem ordered_sequence_not_fixed (heta : 0≤1+eta)
    (ih : SmallerOrdered G S eta) (x : ℕ → G.edgeSet → ℕ)
    (hx : Function.Injective x) (hbad : ∀n,x n ∈ orderedExceptions G O S hG D eta)
    (e : G.edgeSet) (he : e ∈ S) : ¬(∀n,x n e=x 0 e) := by
  intro hfixed
  have hf := ordered_fixedSlice_finite G O S hG D eta heta ih {e} (fun _ => x 0 e)
    (Set.singleton_subset_iff.mpr he) (Set.singleton_nonempty e)
  have hr : (Set.range x).Finite := hf.subset (by
    rintro m ⟨i,rfl⟩
    refine ⟨hbad i,?_⟩
    intro f hf
    have hfe : f=e := hf
    subst f
    exact hfixed i)
  exact Set.infinite_range_of_injective hx hr

/-- Exact source extraction with all designated coordinates divergent. Fixed
coordinates are discharged by the actual absorbed smaller host, with the
ordered conditions proved above rather than assumed hereditary. -/
theorem exists_orderedNormalizedBad (heta : 0≤1+eta)
    (ih : SmallerOrdered G S eta)
    (hinfinite : (orderedExceptions G (canonicalOrientation G) S hG D eta).Infinite) :
    ∃ N : FourLeafPattern.NormalizedBad G S,OrderedBad G S hG D N eta := by
  obtain ⟨x,v,hx,hbad,_,hsplit,_,ht,hr,hsum,hpos,hl⟩ :=
    SubdivisionSubsequence.infinite_set_normalized_extraction
      (orderedExceptions G (canonicalOrientation G) S hG D eta) hinfinite (fun _ => ())
  let N : FourLeafPattern.NormalizedBad G S :=
    ⟨x,v,hx,fun n => (hbad n).1,fun e he => (hsplit e).resolve_left
      (ordered_sequence_not_fixed G (canonicalOrientation G) S hG D eta heta ih x hx hbad e he),
      ht,fun e => (hr e).1,fun e => (hr e).2,hsum,hpos,hl⟩
  exact ⟨N,fun n => (hbad n).2⟩

end ExactPath.OrderedPattern
