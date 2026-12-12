import ExactPath.ComponentAbsorptionReduction
import ExactPath.Transform

/-! # Actual alpha-exception transport in the bounded-coordinate branch -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} (G : SimpleGraph V) (O : Orientation G) (S : Set G.edgeSet)

/-- Actual bad subdivision vectors, with no varying coordinates outside the
specified original edge sites. Counts are numbers of internal vertices. -/
def alphaExceptions : Set (G.edgeSet → ℕ) :=
  {m | (∀ e,e ∉ S → m e=0) ∧ ¬Alpha (graph G O m)}

/-- The part of the actual exceptional set with a prescribed fixed block. -/
def fixedSlice (B : Set G.edgeSet) (a : G.edgeSet → ℕ) : Set (G.edgeSet → ℕ) :=
  {m | m ∈ alphaExceptions G O S ∧ ∀ e ∈ B,m e=a e}

variable [Finite V] (B : Set G.edgeSet) (a : G.edgeSet → ℕ) (hG : G.IsTree)

/-- Every exceptional vector in the fixed slice is sent to an exceptional
vector of the actual absorbed host. The implication uses the proved source
isomorphism, not an assumed representation or rule-out principle. -/
theorem fixedSlice_mapsTo : Set.MapsTo
    (fun m => freshCount G O (fixedCount G B a) (residualCount G B m) hG)
    (fixedSlice G O S B a)
    (alphaExceptions (absorbedHost G O B a) (canonicalOrientation _)
      (absorbedSites G O S B a hG)) := by
  intro m hm
  refine ⟨absorbedCounts_zero_off_sites G O S B a hG m hm.1.1,?_⟩
  intro ha
  exact hm.1.2 ((alpha_iso_iff (absorbIso G O B a m hG hm.2)).mp ha)

 theorem fixedSlice_injOn : Set.InjOn
    (fun m => freshCount G O (fixedCount G B a) (residualCount G B m) hG)
    (fixedSlice G O S B a) := by
  classical
  intro m hm n hn h
  have hr := freshCount_injective G O (fixedCount G B a) hG h
  funext e
  by_cases he : e ∈ B
  · exact (hm.2 e he).trans (hn.2 e he).symm
  · have heq := congrFun hr e
    simpa only [residualCount,if_neg he] using heq

/-- Finiteness for the lower-site actual host closes the bounded-coordinate
slice. This is the precise usable induction step, with the source map derived. -/
theorem fixedSlice_finite
    (hsmall : (alphaExceptions (absorbedHost G O B a) (canonicalOrientation _)
      (absorbedSites G O S B a hG)).Finite) : (fixedSlice G O S B a).Finite :=
  Set.Finite.of_injOn (fixedSlice_mapsTo G O S B a hG)
    (fixedSlice_injOn G O S B a hG) hsmall

include hG in
/-- The bounded-coordinate branch follows from the genuine strict-site
induction hypothesis, applied only to the explicitly constructed host. -/
theorem fixedSlice_finite_of_induction (hBS : B ⊆ S) (hB : B.Nonempty)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      (alphaExceptions H (canonicalOrientation H) T).Finite) :
    (fixedSlice G O S B a).Finite := by
  apply fixedSlice_finite G O S B a hG
  exact ih _ (absorbedHost G O B a) (absorbedSites G O S B a hG)
    (absorbedHost_isTree G O B a hG) (absorbedSites_card_lt G O S B a hG hBS hB)

end ExactPath.ComponentAbsorption
