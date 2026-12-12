import ExactPath.ComponentSubdivisionVertices

/-! # Literal decorated adjacency obtained from the actual major-edge cut -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))
namespace Cut
variable {G F}
variable (P : Cut G F) (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) (k : G.edgeSet → ℕ)

noncomputable def decoratedGraph : SimpleGraph (P.DecoratedVertex hF k) :=
  DecoratedContraction.graph P.encoding (SeedVertex G F k) (seedGraph G F P.orientation k)
    (fun e => .inl (P.parentPort e)) (fun e => .inl (P.childPort e)) (P.MajorLength hF k)

abbrev Old (G : SimpleGraph V) (F : Set (Sym2 V)) := Σ c : Component G F,Fiber G F c

def oldVertex (x : Old G F) : P.DecoratedVertex hF k := .inl ⟨x.1,.inl x.2⟩

 include hG in
 theorem old_adj (x y : Old G F) :
    (graph G P.orientation k).Adj (.inl x.2.val) (.inl y.2.val) ↔
      (P.decoratedGraph hF k).Adj (P.oldVertex hF k x) (P.oldVertex hF k y) := by
  constructor
  · rintro ⟨e,he,heq⟩
    obtain ⟨t,ht⟩ := (P.edgePartition hG hF).surjective e
    cases t with
    | inl t =>
      rcases t with ⟨c,f,hf⟩
      rw [edgePartition_seed] at ht
      subst e
      induction f using Sym2.inductionOn with
      | _ a b =>
        have hp : s(x,y) = s((⟨c,a⟩ : Old G F),⟨c,b⟩) :=
          Sym2.map.injective (ComponentQuotient.vertexEquiv G F).injective heq
        rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨rfl,⟨⟨s(a,b),hf⟩,he,rfl⟩⟩
        · exact Or.inl ⟨rfl,⟨⟨s(a,b),hf⟩,he,Sym2.eq_swap⟩⟩
    | inr t =>
      rw [edgePartition_major] at ht
      subst e
      have hp : s(x,y) = s((⟨P.encoding.parent t.val,P.parentPort t⟩ : Old G F),
          ⟨t.val,P.childPort t⟩) :=
        Sym2.map.injective (ComponentQuotient.vertexEquiv G F).injective
          (heq.trans (P.endpoints t).symm)
      rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨t,he,rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨t,he,rfl,rfl⟩)
  · intro h
    rcases h with ⟨h,ha⟩ | ⟨e,he,hx,hy⟩ | ⟨e,he,hy,hx⟩
    · rcases x with ⟨c,x⟩
      rcases y with ⟨d,y⟩
      change c=d at h
      subst d
      obtain ⟨e,he,heq⟩ := ha
      exact ⟨seedEdge G F c e,he,congrArg (Sym2.map Subtype.val) heq⟩
    · have hx' := congrArg (fun z : Σ c : Component G F,SeedVertex G F k c =>
        match z.2 with | .inl v => some v.val | .inr _ => none) hx
      have hy' := congrArg (fun z : Σ c : Component G F,SeedVertex G F k c =>
        match z.2 with | .inl v => some v.val | .inr _ => none) hy
      have hxv : x.2.val=(P.parentPort e).val := Option.some.inj hx'
      have hyv : y.2.val=(P.childPort e).val := Option.some.inj hy'
      exact ⟨P.majorEdge hF e,he,by rw [hxv,hyv]; exact P.endpoints e⟩
    · have hx' := congrArg (fun z : Σ c : Component G F,SeedVertex G F k c =>
        match z.2 with | .inl v => some v.val | .inr _ => none) hx
      have hy' := congrArg (fun z : Σ c : Component G F,SeedVertex G F k c =>
        match z.2 with | .inl v => some v.val | .inr _ => none) hy
      have hxv : x.2.val=(P.childPort e).val := Option.some.inj hx'
      have hyv : y.2.val=(P.parentPort e).val := Option.some.inj hy'
      exact ⟨P.majorEdge hF e,he,by rw [hxv,hyv]; exact (Sym2.eq_swap).trans (P.endpoints e)⟩

end Cut
end ExactPath.ComponentSubdivision
