import ExactPath.ComponentAbsorptionExceptions
import ExactPath.ComponentAbsorptionBounded

/-! # Genuine smaller-site induction for ordinary graceful exceptions -/
namespace ExactPath.OrdinarySites
open ComponentSubdivision ComponentAbsorption
universe u
variable {V : Type u} (G : SimpleGraph V) (O : Orientation G) (S : Set G.edgeSet)

def gracefulExceptions : Set (G.edgeSet → ℕ) :=
  {m | (∀ e,e∉S → m e=0) ∧ ¬Graceful (graph G O m)}

def gracefulFixedSlice (B : Set G.edgeSet) (a : G.edgeSet → ℕ) : Set (G.edgeSet → ℕ) :=
  {m | m∈gracefulExceptions G O S ∧ ∀ e∈B,m e=a e}

theorem gracefulFixedSlice_subset (B : Set G.edgeSet) (a : G.edgeSet → ℕ) :
    gracefulFixedSlice G O S B a⊆fixedSlice G O S B a := by
  intro m hm
  exact ⟨⟨hm.1.1,fun ha => hm.1.2 ha.graceful⟩,hm.2⟩

variable [Finite V] (B : Set G.edgeSet) (a : G.edgeSet → ℕ) (hG : G.IsTree)

theorem gracefulFixedSlice_mapsTo : Set.MapsTo
    (fun m => freshCount G O (fixedCount G B a) (residualCount G B m) hG)
    (gracefulFixedSlice G O S B a)
    (gracefulExceptions (absorbedHost G O B a) (canonicalOrientation _)
      (absorbedSites G O S B a hG)) := by
  intro m hm
  refine ⟨absorbedCounts_zero_off_sites G O S B a hG m hm.1.1,?_⟩
  intro hg
  exact hm.1.2 ((graceful_iso_iff (absorbIso G O B a m hG hm.2)).mp hg)

theorem gracefulFixedSlice_finite
    (hsmall : (gracefulExceptions (absorbedHost G O B a) (canonicalOrientation _)
      (absorbedSites G O S B a hG)).Finite) :
    (gracefulFixedSlice G O S B a).Finite :=
  Set.Finite.of_injOn (gracefulFixedSlice_mapsTo G O S B a hG)
    ((fixedSlice_injOn G O S B a hG).mono (gracefulFixedSlice_subset G O S B a)) hsmall

include hG in
theorem gracefulFixedSlice_finite_of_induction (hBS : B⊆S) (hB : B.Nonempty)
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      (gracefulExceptions H (canonicalOrientation H) T).Finite) :
    (gracefulFixedSlice G O S B a).Finite := by
  apply gracefulFixedSlice_finite G O S B a hG
  exact ih _ (absorbedHost G O B a) (absorbedSites G O S B a hG)
    (absorbedHost_isTree G O B a hG) (absorbedSites_card_lt G O S B a hG hBS hB)

include hG in
theorem graceful_sequence_not_fixed
    (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
      H.IsTree → Nat.card T<Nat.card S →
      (gracefulExceptions H (canonicalOrientation H) T).Finite)
    (x : ℕ → G.edgeSet → ℕ) (hx : Function.Injective x)
    (hbad : ∀ i,x i∈gracefulExceptions G O S) (e : G.edgeSet) (he : e∈S) :
    ¬∀ i,x i e=x 0 e := by
  intro hfixed
  have hsmall := gracefulFixedSlice_finite_of_induction G O S {e} (fun _ => x 0 e) hG
    (Set.singleton_subset_iff.mpr he) (Set.singleton_nonempty e) ih
  have hrange : (Set.range x).Finite := hsmall.subset (by
    rintro m ⟨i,rfl⟩
    refine ⟨hbad i,?_⟩
    intro f hf
    have hfe : f=e := hf
    subst f
    exact hfixed i)
  exact Set.infinite_range_of_injective hx hrange

end ExactPath.OrdinarySites
