import ExactPath.FourLeafPatternWholeHost
import ExactPath.FourLeafPatternSmallSites
import ExactPath.FourLeafPatternFiniteBounds

/-! # Eventual alpha labeling for arbitrary finite four-leaf designated patterns -/
namespace ExactPath.FourLeafPattern
open ComponentSubdivision ComponentQuotient ComponentAbsorption TreeBranchPattern
open scoped BigOperators

/-- All but finitely many independent subdivision vectors of an actual finite
tree are alpha whenever its actual designated-edge quotient has at most four
leaves. There is no bound on the number of designated edges and no hypothesis
on their relative lengths or on a labeling of the original host. -/
theorem alphaExceptions_finite {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set G.edgeSet) (hG : G.IsTree)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4) :
    (alphaExceptions G (canonicalOrientation G) S).Finite := by
  classical
  suffices hall : ∀ n : ℕ,∀ (W : Type) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      Nat.card T=n → H.IsTree →
      Nat.card (Leaves (quotient H (originalCut H T)))≤4 →
      (alphaExceptions H (canonicalOrientation H) T).Finite from
    hall (Nat.card S) V G S rfl hG hpattern
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H T hcard hH hpattern
    letI : Fintype W := Fintype.ofFinite _
    letI : Fintype H.edgeSet := Fintype.ofFinite _
    have hsmall : ∀ (X : Type) [Finite X] (A : SimpleGraph X) (U : Set A.edgeSet),
        A.IsTree → Nat.card U<Nat.card T →
        Nat.card (Leaves (quotient A (originalCut A U)))≤4 →
        (alphaExceptions A (canonicalOrientation A) U).Finite := by
      intro X _ A U hA hU hp
      exact ih (Nat.card U) (by omega) X A U rfl hA hp
    by_contra hfinite
    obtain ⟨D⟩ := exists_normalizedBad H T hH hpattern hsmall hfinite
    letI : Fintype (Component H D.majorCut) := Fintype.ofFinite _
    exact normalizedBad_impossible H T D hH hpattern hsmall

/-- One threshold on total inserted vertices suffices, even when some
designated lengths remain small while others tend to infinity. -/
theorem total_length_threshold {V : Type} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Set G.edgeSet) (hG : G.IsTree)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4) :
    ∃ N : ℕ,∀ k : G.edgeSet → ℕ,(∀ e,e∉S → k e=0) →
      N≤∑ e,k e → Alpha (graph G (canonicalOrientation G) k) :=
  total_threshold_of_finite_exceptions G S (alphaExceptions_finite G S hG hpattern)

/-- The statement for positive actual replacement-edge lengths. Every edge
outside the designated set retains length one in the literal full source. -/
theorem positive_lengths_finite_exceptions {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set G.edgeSet) (hG : G.IsTree)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4) :
    (positiveLengthExceptions G S).Finite :=
  positiveLengthExceptions_finite G S (alphaExceptions_finite G S hG hpattern)

theorem positive_lengths_threshold {V : Type} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Set G.edgeSet) (hG : G.IsTree)
    (hpattern : Nat.card (Leaves (quotient G (originalCut G S)))≤4) :
    ∃ N : ℕ,∀ L : G.edgeSet → ℕ,(∀ e,0<L e) → (∀ e,e∉S → L e=1) →
      N≤∑ e,(L e-1) → Alpha (full G L) :=
  positive_length_threshold_of_finite_exceptions G S (alphaExceptions_finite G S hG hpattern)

/-- In particular, four arbitrary original sites need no separate pattern
hypothesis, irrespective of branching inside the fixed host. -/
theorem four_site_alpha_exceptions_finite {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set G.edgeSet) (hG : G.IsTree) (hS : Nat.card S≤4) :
    (alphaExceptions G (canonicalOrientation G) S).Finite :=
  alphaExceptions_finite G S hG (four_site_pattern_bound G S hG hS)

theorem four_site_positive_lengths_threshold {V : Type} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Set G.edgeSet) (hG : G.IsTree) (hS : Nat.card S≤4) :
    ∃ N : ℕ,∀ L : G.edgeSet → ℕ,(∀ e,0<L e) → (∀ e,e∉S → L e=1) →
      N≤∑ e,(L e-1) → Alpha (full G L) :=
  positive_lengths_threshold G S hG (four_site_pattern_bound G S hG hS)

end ExactPath.FourLeafPattern
