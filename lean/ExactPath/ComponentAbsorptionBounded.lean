import ExactPath.ComponentAbsorptionInduction

/-! # Finite bounded slices and the zero-site induction base -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision
universe u
variable {V : Type u} (G : SimpleGraph V) (O : Orientation G)

/-- With no designated sites there is only the zero vector, regardless of
whether the fixed host itself is alpha labelable. -/
theorem alphaExceptions_empty_finite : (alphaExceptions G O ∅).Finite := by
  apply (Set.finite_singleton (fun _ : G.edgeSet => 0)).subset
  intro m hm
  apply Set.mem_singleton_iff.mpr
  funext e
  exact hm.1 e (Set.notMem_empty e)

variable [Finite V] (S : Set G.edgeSet) (hG : G.IsTree)
  (ih : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (T : Set H.edgeSet),
    H.IsTree → Nat.card T<Nat.card S →
    (alphaExceptions H (canonicalOrientation H) T).Finite)

include hG ih in
/-- Under the strict-site induction hypothesis, all exceptions with any one
specified bounded coordinate form a finite set. This is a proved finite union
of actual absorbed-host slices, not a compactness or rule-out assumption. -/
theorem bounded_coordinate_exceptions_finite (e : G.edgeSet) (he : e ∈ S) (K : ℕ) :
    {m ∈ alphaExceptions G O S | m e≤K}.Finite := by
  classical
  have hs : (⋃ k : Fin (K+1),fixedSlice G O S {e} (fun _ => k.val)).Finite :=
    Set.finite_iUnion (fun k => fixedSlice_finite_of_induction G O S {e}
      (fun _ => k.val) hG (Set.singleton_subset_iff.mpr he) (Set.singleton_nonempty e) ih)
  apply hs.subset
  intro m hm
  apply Set.mem_iUnion.mpr
  have hmk : m e≤K := hm.2
  refine ⟨⟨m e,by omega⟩,hm.1,?_⟩
  intro f hf
  have hfe : f=e := hf
  subst f
  rfl

end ExactPath.ComponentAbsorption
