import ExactPath.ComponentAbsorptionPatternInduction
import ExactPath.ComponentMinorPatternInduction
import ExactPath.ComponentSeedAsymptotics

/-! # Actual normalized counterexample sequences for four-leaf-pattern induction -/
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern Filter Topology
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet)

/-- All data are extracted from an actual infinite alpha-exception set.
The designated coordinates all diverge because the bounded branch was
already discharged using the strict smaller-pattern induction hypothesis. -/
structure NormalizedBad where
  counts : ℕ → G.edgeSet → ℕ
  limit : G.edgeSet → ℝ
  injective : Function.Injective counts
  bad : ∀ i,counts i ∈ alphaExceptions G (canonicalOrientation G) S
  divergent : ∀ e ∈ S,Tendsto (fun i => counts i e) atTop atTop
  total_diverges : Tendsto (fun i => ∑ e,counts i e) atTop atTop
  limit_nonneg : ∀ e,0≤limit e
  limit_le_one : ∀ e,limit e≤1
  limit_sum : ∑ e,limit e=1
  positive_limit : ∃ e,0<limit e
  converges : ∀ e,Tendsto (fun i => SubdivisionSubsequence.ratio (counts i) e)
    atTop (𝓝 (limit e))

 theorem exists_normalizedBad (hG : G.IsTree)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      Nat.card (Leaves (quotient H (originalCut H T)))≤4 →
      (alphaExceptions H (canonicalOrientation H) T).Finite)
    (hinfinite : (alphaExceptions G (canonicalOrientation G) S).Infinite) :
    Nonempty (NormalizedBad G S) := by
  obtain ⟨x,r,hx,hbad,_,hsplit,_,ht,hr,hsum,hpos,hl⟩ :=
    SubdivisionSubsequence.infinite_set_normalized_extraction
      (alphaExceptions G (canonicalOrientation G) S) hinfinite (fun _ => ())
  refine ⟨⟨x,r,hx,hbad,?_,ht,fun e => (hr e).1,fun e => (hr e).2,hsum,hpos,hl⟩⟩
  intro e he
  exact (hsplit e).resolve_left
    (pattern_exception_sequence_not_fixed G (canonicalOrientation G) S hG 4 hpattern ih
      x hx hbad e he)

namespace NormalizedBad
variable {G S} (D : NormalizedBad G S)

omit [Fintype V] in
 theorem zero_off_sites (i : ℕ) (e : G.edgeSet) (he : e ∉ S) : D.counts i e=0 :=
  (D.bad i).1 e he

 theorem limit_zero_off_sites (e : G.edgeSet) (he : e ∉ S) : D.limit e=0 := by
  have hz : ∀ i,SubdivisionSubsequence.ratio (D.counts i) e=0 := by
    intro i
    simp only [SubdivisionSubsequence.ratio,D.zero_off_sites i e he,Nat.cast_zero,zero_div]
  exact tendsto_nhds_unique (D.converges e) (by
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))

/-- The major cut consists of actual original designated edges. -/
abbrev majorCut := majorEdges G D.limit

omit [Fintype V] in
 theorem majorCut_nonempty : D.majorCut.Nonempty := by
  obtain ⟨e,he⟩ := D.positive_limit
  exact ⟨e.val,e,rfl,he⟩

omit [Fintype V] in
 theorem majorCut_subset_edges : D.majorCut ⊆ G.edgeSet := majorEdges_subset G D.limit

 theorem majorCut_subset_sites : D.majorCut ⊆ originalCut G S := by
  rintro q ⟨e,rfl,he⟩
  have hs : e ∈ S := by
    by_contra hn
    rw [D.limit_zero_off_sites e hn] at he
    exact (lt_irrefl 0) he
  exact ⟨e,hs,rfl⟩

 theorem major_positive_eventually : ∀ᶠ i in atTop,∀ e : G.edgeSet,e.val ∈ D.majorCut → 0<D.counts i e := by
  classical
  apply Filter.eventually_all.mpr
  intro e
  by_cases he : e.val ∈ D.majorCut
  · have hs : e ∈ S := (originalCut_mem G S e).mp (D.majorCut_subset_sites he)
    exact ((D.divergent e hs).eventually (eventually_ge_atTop 1)).mono (fun _ h _ => h)
  · exact Filter.Eventually.of_forall (fun _ h => (he h).elim)

end NormalizedBad
end ExactPath.FourLeafPattern
