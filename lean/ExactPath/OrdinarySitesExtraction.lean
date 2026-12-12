import ExactPath.OrdinarySitesAbsorption
import ExactPath.FourLeafPatternExtraction

/-! # Ordinary bad sequences retaining the reusable actual multiscale data -/
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentAbsorption FourLeafPattern Filter Topology
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
  (S : Set G.edgeSet)

/-- Ordinary failures are also alpha failures, so every source identity and
asymptotic estimate in the actual decomposition can be reused unchanged. -/
structure Bad extends NormalizedBad G S where
  nongraceful : ∀ i,¬Graceful (graph G (canonicalOrientation G) (counts i))

theorem exists_bad (hG : G.IsTree)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      (gracefulExceptions H (canonicalOrientation H) T).Finite)
    (hinfinite : (gracefulExceptions G (canonicalOrientation G) S).Infinite) :
    Nonempty (Bad G S) := by
  obtain ⟨x,r,hx,hbad,_,hsplit,_,ht,hr,hsum,hpos,hl⟩ :=
    SubdivisionSubsequence.infinite_set_normalized_extraction
      (gracefulExceptions G (canonicalOrientation G) S) hinfinite (fun _ => ())
  have hdiv : ∀ e∈S,Tendsto (fun i => x i e) atTop atTop := by
    intro e he
    exact (hsplit e).resolve_left
      (graceful_sequence_not_fixed G (canonicalOrientation G) S hG ih x hx hbad e he)
  refine ⟨⟨⟨x,r,hx,?_,hdiv,ht,fun e => (hr e).1,fun e => (hr e).2,hsum,hpos,hl⟩,
    fun i => (hbad i).2⟩⟩
  intro i
  exact ⟨(hbad i).1,fun ha => (hbad i).2 ha.graceful⟩

end ExactPath.OrdinarySites
