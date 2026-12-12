import ExactPath.ComponentAbsorptionExceptions
import ExactPath.SubdivisionSubsequence

/-! # The bounded-coordinate branch of actual graph finite-exception induction -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision Filter
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (S : Set G.edgeSet) (hG : G.IsTree)
  (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
    H.IsTree → Nat.card T<Nat.card S →
    (alphaExceptions H (canonicalOrientation H) T).Finite)

include hG ih in
/-- Under the genuine smaller-site induction hypothesis, an infinite bad
sequence cannot keep any designated coordinate fixed. The smaller host and
its source isomorphisms are constructed by fixed-coordinate absorption. -/
theorem exception_sequence_not_fixed (x : ℕ → G.edgeSet → ℕ)
    (hx : Function.Injective x) (hbad : ∀ i,x i ∈ alphaExceptions G O S)
    (e : G.edgeSet) (he : e ∈ S) : ¬(∀ i,x i e=x 0 e) := by
  intro hfixed
  have hsmall := fixedSlice_finite_of_induction G O S {e} (fun _ => x 0 e) hG
    (Set.singleton_subset_iff.mpr he) (Set.singleton_nonempty e) ih
  have hrange : (Set.range x).Finite := hsmall.subset (by
    rintro m ⟨i,rfl⟩
    refine ⟨hbad i,?_⟩
    intro f hf
    have hfe : f=e := hf
    subst f
    exact hfixed i)
  exact Set.infinite_range_of_injective hx hrange

include hG ih in
/-- Every infinite actual alpha-exception set has a decorated sequence in
which all designated sites diverge, once lower-site hosts are known. This
closes the bounded-coordinate branch, leaving only the all-divergent
multiscale labeling construction. No numerical rule-out provider is assumed. -/
theorem infinite_exceptions_divergent_sequence {C : Type*} [Finite C]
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
  exact (hs e).resolve_left (exception_sequence_not_fixed G O S hG ih x hx hb e he)

end ExactPath.ComponentAbsorption
