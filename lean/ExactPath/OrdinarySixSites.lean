import ExactPath.OrdinarySitesSingleMajorLift
import ExactPath.OrdinarySitesFiniteBounds

/-! # Six independent subdivisions of an actual fixed finite tree -/
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentQuotient ComponentAbsorption ComponentMinorPattern
  FourLeafPattern Filter
open scoped BigOperators

theorem six_bad_impossible {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Set G.edgeSet) (hG : G.IsTree) (D : Bad G S) (hS : Nat.card S≤6) : False := by
  letI : Fintype (Component G D.toNormalizedBad.majorCut) := Fintype.ofFinite _
  have hevent : ∀ᶠ t in atTop,Graceful (graph G (canonicalOrientation G) (D.counts t)) := by
    by_cases hmajor : Nat.card D.toNormalizedBad.majorCut=1
    · exact eventually_graceful_single_major G S D.toNormalizedBad hG hS hmajor
    · have hpos := major_site_count_pos G S D.toNormalizedBad
      exact eventually_graceful_of_four_site_minors G S D.toNormalizedBad hG hS
        (six_site_multiple_major_minor_bound G S hG D.toNormalizedBad hS (by omega))
  obtain ⟨t,ht⟩ := hevent.exists
  exact D.nongraceful t ht

/-- Every actual finite tree has only finitely many nongraceful subdivision
vectors at any set of at most six original edge sites. This includes all
relative-length regimes and the six-star major quotient. -/
theorem six_site_graceful_exceptions_finite {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set G.edgeSet) (hG : G.IsTree) (hS : Nat.card S≤6) :
    (gracefulExceptions G (canonicalOrientation G) S).Finite := by
  classical
  letI : Fintype V := Fintype.ofFinite _
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  have hsmall : ∀ (W : Type) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      (gracefulExceptions H (canonicalOrientation H) T).Finite := by
    intro W _ H T hH hT
    exact five_site_graceful_exceptions_finite H T hH (by omega)
  by_contra hfinite
  obtain ⟨D⟩ := exists_bad G S hG hsmall hfinite
  exact six_bad_impossible G S hG D hS

theorem six_site_positive_lengths_finite_exceptions {V : Type} [Finite V]
    (G : SimpleGraph V) (S : Set G.edgeSet) (hG : G.IsTree) (hS : Nat.card S≤6) :
    (positiveLengthExceptions G S).Finite :=
  positiveLengthExceptions_finite G S (six_site_graceful_exceptions_finite G S hG hS)

/-- A threshold on the total number of inserted vertices gives the literal
prescribed subdivision, with unit lengths on all nonselected original edges. -/
theorem six_site_positive_lengths_threshold {V : Type} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (S : Set G.edgeSet)
    (hG : G.IsTree) (hS : Nat.card S≤6) :
    ∃ N : ℕ,∀ L : G.edgeSet → ℕ,(∀ e,0<L e) → (∀ e,e∉S → L e=1) →
      N≤∑ e,(L e-1) → Graceful (full G L) :=
  positive_length_threshold_of_finite_exceptions G S (six_site_graceful_exceptions_finite G S hG hS)

theorem five_site_positive_lengths_finite_exceptions {V : Type} [Finite V]
    (G : SimpleGraph V) (S : Set G.edgeSet) (hG : G.IsTree) (hS : Nat.card S≤5) :
    (positiveLengthExceptions G S).Finite :=
  positiveLengthExceptions_finite G S (five_site_graceful_exceptions_finite G S hG hS)

theorem five_site_positive_lengths_threshold {V : Type} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (S : Set G.edgeSet)
    (hG : G.IsTree) (hS : Nat.card S≤5) :
    ∃ N : ℕ,∀ L : G.edgeSet → ℕ,(∀ e,0<L e) → (∀ e,e∉S → L e=1) →
      N≤∑ e,(L e-1) → Graceful (full G L) :=
  positive_length_threshold_of_finite_exceptions G S (five_site_graceful_exceptions_finite G S hG hS)

end ExactPath.OrdinarySites
