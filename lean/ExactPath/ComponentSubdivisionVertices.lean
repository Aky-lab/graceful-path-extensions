import ExactPath.ComponentSubdivisionSeeds
import ExactPath.DecoratedContractionGraph

/-! # Exact regrouping of all literal old and interior vertices -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))
namespace Cut
variable {G F}
variable (P : Cut G F) (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) (k : G.edgeSet → ℕ)

abbrev MajorLength (e : P.Major) := k (P.majorEdge hF e)
abbrev DecoratedVertex := DecoratedContraction.Vertex (SeedVertex G F k) (P.MajorLength hF k)

/-- Flattening forgets only component tags, never an old vertex or source edge. -/
def flatten : P.DecoratedVertex hF k → Vertex G k
  | .inl ⟨c,.inl v⟩ => .inl v.val
  | .inl ⟨c,.inr ⟨e,j⟩⟩ => .inr ⟨seedEdge G F c e,j⟩
  | .inr ⟨e,j⟩ => .inr ⟨P.majorEdge hF e,j⟩

 include hG in
 theorem flatten_injective : Function.Injective (P.flatten hF k) := by
  intro x y h
  have hed : Function.Injective (fun d : (Σ c : Component G F,
      (componentGraph G F c).edgeSet) ⊕ P.Major => P.edgePartition hG hF d) :=
    (P.edgePartition hG hF).injective
  cases x with
  | inl x =>
    rcases x with ⟨c,x⟩
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        rcases y with ⟨d,y⟩
        cases y with
        | inl y =>
          have hv : x.val = y.val := Sum.inl.inj h
          have hc : c = d := x.property.symm.trans (hv ▸ y.property)
          subst d
          have hx : x=y := Subtype.ext hv
          subst y
          rfl
        | inr y => cases h
      | inr y => cases h
    | inr x =>
      rcases x with ⟨e,i⟩
      cases y with
      | inl y =>
        rcases y with ⟨d,y⟩
        cases y with
        | inl y => cases h
        | inr y =>
          rcases y with ⟨f,j⟩
          have he : seedEdge G F c e = seedEdge G F d f := congrArg Sigma.fst (Sum.inr.inj h)
          have hh : (⟨c,e⟩ : Σ c : Component G F,(componentGraph G F c).edgeSet)=⟨d,f⟩ :=
            Sum.inl.inj (hed he)
          cases hh
          have hi : i=j := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
          subst j
          rfl
      | inr y =>
        have he := congrArg Sigma.fst (Sum.inr.inj h)
        have hh : P.edgePartition hG hF (.inl ⟨c,e⟩) = P.edgePartition hG hF (.inr y.1) := by
          simpa only [edgePartition_seed,edgePartition_major] using he
        have hh' := hed hh
        cases hh'
  | inr x =>
    rcases x with ⟨e,i⟩
    cases y with
    | inl y =>
      rcases y with ⟨d,y⟩
      cases y with
      | inl y => cases h
      | inr y =>
        have he := congrArg Sigma.fst (Sum.inr.inj h)
        have hh : P.edgePartition hG hF (.inr e) = P.edgePartition hG hF (.inl ⟨d,y.1⟩) := by
          simpa only [edgePartition_seed,edgePartition_major] using he
        have hh' := hed hh
        cases hh'
    | inr y =>
      rcases y with ⟨f,j⟩
      have he : P.majorEdge hF e = P.majorEdge hF f := congrArg Sigma.fst (Sum.inr.inj h)
      have hef := P.majorEdge_injective hF he
      subst f
      have hi : i=j := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
      subst j
      rfl

 include hG in
 theorem flatten_surjective : Function.Surjective (P.flatten hF k) := by
  intro x
  cases x with
  | inl v => exact ⟨.inl ⟨componentOf G F v,.inl ⟨v,rfl⟩⟩,rfl⟩
  | inr x =>
    rcases x with ⟨e,j⟩
    obtain ⟨d,hd⟩ := (P.edgePartition hG hF).surjective e
    cases d with
    | inl d =>
      rcases d with ⟨c,f⟩
      rw [edgePartition_seed] at hd
      subst e
      exact ⟨.inl ⟨c,.inr ⟨f,j⟩⟩,rfl⟩
    | inr d =>
      rw [edgePartition_major] at hd
      subst e
      exact ⟨.inr ⟨d,j⟩,rfl⟩

noncomputable def vertexEquiv : P.DecoratedVertex hF k ≃ Vertex G k :=
  Equiv.ofBijective (P.flatten hF k) ⟨P.flatten_injective hG hF k,P.flatten_surjective hG hF k⟩

@[simp] theorem vertexEquiv_old (c : Component G F) (v : Fiber G F c) :
    P.vertexEquiv hG hF k (.inl ⟨c,.inl v⟩) = .inl v.val := rfl
@[simp] theorem vertexEquiv_minor (c : Component G F)
    (e : (componentGraph G F c).edgeSet) (j : Fin (k (seedEdge G F c e))) :
    P.vertexEquiv hG hF k (.inl ⟨c,.inr ⟨e,j⟩⟩) = .inr ⟨seedEdge G F c e,j⟩ := rfl
@[simp] theorem vertexEquiv_major (e : P.Major) (j : Fin (P.MajorLength hF k e)) :
    P.vertexEquiv hG hF k (.inr ⟨e,j⟩) = .inr ⟨P.majorEdge hF e,j⟩ := rfl

end Cut
end ExactPath.ComponentSubdivision
