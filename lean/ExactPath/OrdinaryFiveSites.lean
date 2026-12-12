import ExactPath.OrdinarySitesExtraction
import ExactPath.OrdinarySitesLift

/-! # Five arbitrary subdivision sites in an actual finite host -/
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  FourLeafPattern Filter
open scoped BigOperators

theorem five_bad_impossible {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Set G.edgeSet) (hG : G.IsTree) (D : Bad G S) (hS : Nat.card S≤5) : False := by
  letI : Fintype (Component G D.toNormalizedBad.majorCut) := Fintype.ofFinite _
  obtain ⟨t,ht⟩ := (eventually_graceful_of_four_site_minors G S D.toNormalizedBad hG
    (by omega : Nat.card S≤6) (five_site_minor_bound G S hG D.toNormalizedBad hS)).exists
  exact D.nongraceful t ht

/-- All but finitely many independent subdivisions at up to five arbitrary
original edges are graceful, with no labeling or comparability assumption. -/
theorem five_site_graceful_exceptions_finite {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set G.edgeSet) (hG : G.IsTree) (hS : Nat.card S≤5) :
    (gracefulExceptions G (canonicalOrientation G) S).Finite := by
  classical
  suffices hall : ∀ n : ℕ,n≤5 →
      ∀ (W : Type) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      Nat.card T=n → H.IsTree → (gracefulExceptions H (canonicalOrientation H) T).Finite from
    hall (Nat.card S) hS V G S rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn W _ H T hcard hH
    letI : Fintype W := Fintype.ofFinite _
    letI : Fintype H.edgeSet := Fintype.ofFinite _
    have hsmall : ∀ (X : Type) [Finite X] (A : SimpleGraph X) (U : Set A.edgeSet),
        A.IsTree → Nat.card U<Nat.card T →
        (gracefulExceptions A (canonicalOrientation A) U).Finite := by
      intro X _ A U hA hU
      exact ih (Nat.card U) (by omega) (by omega) X A U rfl hA
    by_contra hfinite
    obtain ⟨D⟩ := exists_bad H T hH hsmall hfinite
    exact five_bad_impossible H T hH D (by omega)

end ExactPath.OrdinarySites
