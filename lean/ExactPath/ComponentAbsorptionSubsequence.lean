import ExactPath.ComponentAbsorptionReduction
import ExactPath.SubdivisionSubsequence

/-! # Exact host reduction along fixed-or-divergent sequences -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision Filter
universe u
variable {V : Type u} [Finite V] (G : SimpleGraph V) (O : Orientation G)
  (S : Set G.edgeSet) (x : ℕ → G.edgeSet → ℕ) (hG : G.IsTree)

/-- Only designated coordinates that are exactly constant are absorbed. -/
def stableSites : Set G.edgeSet := {e | e ∈ S ∧ ∀ i,x i e=x 0 e}

omit [Finite V] in
 theorem stableSites_subset : stableSites G S x ⊆ S := fun _ h => h.1

omit [Finite V] in
 theorem stableSites_fixed : ∀ i e,e ∈ stableSites G S x → x i e=x 0 e :=
  fun i _ h => h.2 i

noncomputable def reducedCounts (i : ℕ) :
    (absorbedHost G O (stableSites G S x) (x 0)).edgeSet → ℕ :=
  freshCount G O (fixedCount G (stableSites G S x) (x 0))
    (residualCount G (stableSites G S x) (x i)) hG

/-- The source iso is constructed for each member of the sequence, rather
than supplied by an induction hypothesis or a graph-representation provider. -/
noncomputable def reducedIso (i : ℕ) :
    graph (absorbedHost G O (stableSites G S x) (x 0)) (canonicalOrientation _)
      (reducedCounts G O S x hG i) ≃g graph G O (x i) :=
  absorbIso G O (stableSites G S x) (x 0) (x i) hG (stableSites_fixed G S x i)

@[simp] theorem reducedIso_original (i : ℕ) (v : V) :
    reducedIso G O S x hG i (.inl (.inl v))=.inl v :=
  absorbIso_original G O _ _ _ hG _ v

 theorem reducedCounts_injective (hx : Function.Injective x) :
    Function.Injective (reducedCounts G O S x hG) :=
  absorbedSequence_injective G O (stableSites G S x) (x 0) hG x hx
    (stableSites_fixed G S x)

 theorem reducedCounts_zero_off_sites (hx : ∀ i e,e ∉ S → x i e=0)
    (i : ℕ) (f : (absorbedHost G O (stableSites G S x) (x 0)).edgeSet)
    (hf : f ∉ absorbedSites G O S (stableSites G S x) (x 0) hG) :
    reducedCounts G O S x hG i f=0 :=
  absorbedCounts_zero_off_sites G O S _ _ hG (x i) (hx i) f hf

/-- Every remaining coordinate diverges on the actual absorbed host. -/
theorem reducedCounts_diverge
    (hsplit : ∀ e,(∀ i,x i e=x 0 e) ∨ Tendsto (fun i => x i e) atTop atTop)
    (f : absorbedSites G O S (stableSites G S x) (x 0) hG) :
    Tendsto (fun i => reducedCounts G O S x hG i f.val) atTop atTop := by
  classical
  let e := (origin G O (fixedCount G (stableSites G S x) (x 0)) hG f.val).1
  have he : e ∈ S ∧ e ∉ stableSites G S x := f.property
  have hd := (hsplit e).resolve_left (fun h => he.2 ⟨he.1,h⟩)
  change Tendsto (fun i => if e ∈ stableSites G S x then 0 else x i e) atTop atTop
  simpa only [if_neg he.2] using hd

/-- A fixed designated coordinate yields a strict induction step. -/
theorem reducedSites_card_lt (hfixed : ∃ e ∈ S,∀ i,x i e=x 0 e) :
    Nat.card (absorbedSites G O S (stableSites G S x) (x 0) hG)<Nat.card S := by
  apply absorbedSites_card_lt G O S _ _ hG (stableSites_subset G S x)
  exact hfixed

/-- An injective sequence of actual subdivision vectors reduces to another
injective sequence on an actual fixed finite tree, with all remaining sites
divergent. If any designated coordinate was fixed, the site count drops.
This supplies the bounded-coordinate branch of graph induction concretely. -/
theorem extracted_reduction (hx : Function.Injective x)
    (hsupport : ∀ i e,e ∉ S → x i e=0) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧
      let y := fun i => x (φ i)
      let B := stableSites G S y
      let H := absorbedHost G O B (y 0)
      let T := absorbedSites G O S B (y 0) hG
      let z := reducedCounts G O S y hG
      H.IsTree ∧ Function.Injective z ∧
      (∀ i e,e ∉ T → z i e=0) ∧
      (∀ e : T,Tendsto (fun i => z i e.val) atTop atTop) ∧
      (∀ i,Nonempty (graph H (canonicalOrientation H) (z i) ≃g graph G O (y i))) ∧
      (B.Nonempty → Nat.card T<Nat.card S) := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨φ,hφ,hsplit⟩ := SubdivisionSubsequence.fixed_or_divergent_subsequence x
  refine ⟨φ,hφ,?_⟩
  dsimp only
  refine ⟨absorbedHost_isTree G O _ _ hG,
    reducedCounts_injective G O S _ hG (hx.comp hφ.injective),
    reducedCounts_zero_off_sites G O S _ hG (fun i => hsupport (φ i)),
    reducedCounts_diverge G O S _ hG hsplit,
    fun i => ⟨reducedIso G O S _ hG i⟩,?_⟩
  exact absorbedSites_card_lt G O S _ _ hG (stableSites_subset G S _)

end ExactPath.ComponentAbsorption
