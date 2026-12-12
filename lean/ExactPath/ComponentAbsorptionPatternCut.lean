import ExactPath.ComponentAbsorptionCuts

/-! # Original-edge cuts and literal old endpoints after absorption -/
namespace ExactPath.ComponentAbsorption
open ComponentSubdivision ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (M : Set G.edgeSet)

/-- A designated set of actual edges, viewed as unordered original edges. -/
def originalCut : Set (Sym2 V) := Subtype.val '' M

 theorem originalCut_subset : originalCut G M ⊆ G.edgeSet := by
  rintro e ⟨f,_,rfl⟩
  exact f.property

noncomputable def originalCutEquiv : M ≃ originalCut G M :=
  Equiv.Set.image Subtype.val M Subtype.val_injective

 theorem originalCut_card : Nat.card (originalCut G M)=Nat.card M :=
  Nat.card_congr (originalCutEquiv G M).symm

@[simp] theorem originalCut_mem (e : G.edgeSet) : e.val ∈ originalCut G M ↔ e ∈ M := by
  constructor
  · rintro ⟨f,hf,hfe⟩
    exact (Subtype.ext hfe : f=e) ▸ hf
  · intro he
    exact ⟨e,he,rfl⟩

variable [Finite V] (O : Orientation G) (b : G.edgeSet → ℕ) (hG : G.IsTree)
  (hb : ∀ e ∈ M,b e=0)

include hb in
/-- The surviving actual cut contains exactly the original endpoints of the
remaining edges. Fixed interiors are never selected cut vertices. -/
theorem liftedCut_eq_old_image : liftedCut G O b hG M=
    Sym2.map (Sum.inl : V → Vertex G b) '' originalCut G M := by
  ext q
  constructor
  · intro hq
    obtain ⟨e,he⟩ := (liftedCutEquiv G O b hG M hb).surjective ⟨q,hq⟩
    refine ⟨e.val.val,⟨e.val,e.property,rfl⟩,?_⟩
    exact (liftedCutEquiv_endpoints G O b hG M hb e).symm.trans (congrArg Subtype.val he)
  · rintro ⟨q,⟨e,he,rfl⟩,rfl⟩
    rw [← liftedCutEquiv_endpoints G O b hG M hb ⟨e,he⟩]
    exact (liftedCutEquiv G O b hG M hb ⟨e,he⟩).property

include hb in
 theorem liftedCut_old_iff (e : Sym2 V) :
    e.map (Sum.inl : V → Vertex G b) ∈ liftedCut G O b hG M ↔ e ∈ originalCut G M := by
  rw [liftedCut_eq_old_image G M O b hG hb]
  constructor
  · rintro ⟨f,hf,hfe⟩
    have he : f=e := Sym2.map.injective Sum.inl_injective hfe
    exact he ▸ hf
  · intro he
    exact ⟨e,he,rfl⟩

end ExactPath.ComponentAbsorption
