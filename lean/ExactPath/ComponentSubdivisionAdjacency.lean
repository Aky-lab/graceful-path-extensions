import ExactPath.ComponentSubdivisionAssembly

/-! # Verification of all mixed original/interior adjacencies -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} {G : SimpleGraph V} {F : Set (Sym2 V)}
namespace Cut
variable (P : Cut G F) (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet) (k : G.edgeSet → ℕ)

private def seedOldValue (x : Σ c : Component G F,SeedVertex G F k c) : Option V :=
  match x.2 with | .inl v => some v.val | .inr _ => none

 theorem interior_ne_old (c d : Component G F) (e : (componentGraph G F c).edgeSet)
    (j : Fin (k (seedEdge G F c e))) (v : Fiber G F d) :
    (⟨c,.inr ⟨e,j⟩⟩ : Σ c : Component G F,SeedVertex G F k c) ≠ ⟨d,.inl v⟩ := by
  intro h
  have h' := congrArg (seedOldValue k) h
  cases h'

 theorem seed_to_interior_adj (x : Σ c : Component G F,SeedVertex G F k c)
    (d : Component G F) (e : (componentGraph G F d).edgeSet)
    (j : Fin (k (seedEdge G F d e))) :
    (P.decoratedGraph hF k).Adj (.inl x) (.inl ⟨d,.inr ⟨e,j⟩⟩) ↔
      ∃ h : x.1=d, (seedGraph G F P.orientation k x.1).Adj x.2 (h.symm ▸ .inr ⟨e,j⟩) := by
  constructor
  · rintro (h | ⟨f,_,_,hy⟩ | ⟨f,_,hy,_⟩)
    · exact h
    · exact (interior_ne_old k d _ e j (P.childPort f) hy).elim
    · exact (interior_ne_old k d _ e j (P.parentPort f) hy).elim
  · exact Or.inl

 theorem old_minor_adj (c d : Component G F) (x : Fiber G F c)
    (e : (componentGraph G F d).edgeSet) (j : Fin (k (seedEdge G F d e))) :
    (graph G P.orientation k).Adj (.inl x.val) (.inr ⟨seedEdge G F d e,j⟩) ↔
      (P.decoratedGraph hF k).Adj (.inl ⟨c,.inl x⟩) (.inl ⟨d,.inr ⟨e,j⟩⟩) := by
  rw [seed_to_interior_adj]
  constructor
  · rintro (⟨hx,hj⟩ | ⟨hx,hj⟩)
    · have hc : c=d := x.property.symm.trans (hx ▸ (seedEdge_endpoint_mem G F P.orientation d e).1)
      subst d
      exact ⟨rfl,Or.inl ⟨Subtype.ext hx,hj⟩⟩
    · have hc : c=d := x.property.symm.trans (hx ▸ (seedEdge_endpoint_mem G F P.orientation d e).2)
      subst d
      exact ⟨rfl,Or.inr ⟨Subtype.ext hx,hj⟩⟩
  · rintro ⟨hc,h⟩
    change c=d at hc
    subst d
    rcases h with ⟨hx,hj⟩ | ⟨hx,hj⟩
    · exact Or.inl ⟨congrArg Subtype.val hx,hj⟩
    · exact Or.inr ⟨congrArg Subtype.val hx,hj⟩

 include hG in
 theorem minor_minor_adj (c d : Component G F)
    (e : (componentGraph G F c).edgeSet) (f : (componentGraph G F d).edgeSet)
    (i : Fin (k (seedEdge G F c e))) (j : Fin (k (seedEdge G F d f))) :
    (graph G P.orientation k).Adj (.inr ⟨seedEdge G F c e,i⟩) (.inr ⟨seedEdge G F d f,j⟩) ↔
      (P.decoratedGraph hF k).Adj (.inl ⟨c,.inr ⟨e,i⟩⟩) (.inl ⟨d,.inr ⟨f,j⟩⟩) := by
  rw [seed_to_interior_adj]
  constructor
  · rintro ⟨he,hij⟩
    have hh : (⟨c,e⟩ : Σ c : Component G F,(componentGraph G F c).edgeSet)=⟨d,f⟩ :=
      Sum.inl.inj ((P.edgePartition hG hF).injective he)
    cases hh
    exact ⟨rfl,rfl,hij⟩
  · rintro ⟨hc,h⟩
    change c=d at hc
    subst d
    obtain ⟨he,hij⟩ := h
    exact ⟨congrArg (seedEdge G F c) he,hij⟩

 theorem old_major_adj (c : Component G F) (x : Fiber G F c)
    (e : P.Major) (j : Fin (P.MajorLength hF k e)) :
    (graph G P.orientation k).Adj (.inl x.val) (.inr ⟨P.majorEdge hF e,j⟩) ↔
      (P.decoratedGraph hF k).Adj (.inl ⟨c,.inl x⟩) (.inr ⟨e,j⟩) := by
  change ((x.val = P.orientation.left (P.majorEdge hF e) ∧ j.val=0) ∨
      (x.val=P.orientation.right (P.majorEdge hF e) ∧ j.val+1=k (P.majorEdge hF e))) ↔ _
  rw [orientation_major_left,orientation_major_right]
  have hp : x.val=(P.parentPort e).val ↔
      (⟨c,.inl x⟩ : Σ c : Component G F,SeedVertex G F k c)=⟨P.encoding.parent e.val,.inl (P.parentPort e)⟩ := by
    constructor
    · intro h
      have hh : (⟨c,x⟩ : Old G F) =
          ⟨P.encoding.parent e.val,P.parentPort e⟩ :=
        (ComponentQuotient.vertexEquiv G F).injective h
      cases hh
      rfl
    · intro h
      exact Option.some.inj (congrArg (seedOldValue k) h)
  have hc : x.val=(P.childPort e).val ↔
      (⟨c,.inl x⟩ : Σ c : Component G F,SeedVertex G F k c)=⟨e.val,.inl (P.childPort e)⟩ := by
    constructor
    · intro h
      have hh : (⟨c,x⟩ : Old G F)=⟨e.val,P.childPort e⟩ :=
        (ComponentQuotient.vertexEquiv G F).injective h
      cases hh
      rfl
    · intro h
      exact Option.some.inj (congrArg (seedOldValue k) h)
  exact or_congr (and_congr_left fun _ => hp) (and_congr_left fun _ => hc)

 include hG in
 theorem minor_major_not_adj (c : Component G F) (f : (componentGraph G F c).edgeSet)
    (i : Fin (k (seedEdge G F c f))) (e : P.Major) (j : Fin (P.MajorLength hF k e)) :
    ¬(graph G P.orientation k).Adj (.inr ⟨seedEdge G F c f,i⟩) (.inr ⟨P.majorEdge hF e,j⟩) := by
  intro h
  have hh : P.edgePartition hG hF (.inl ⟨c,f⟩)=P.edgePartition hG hF (.inr e) := by
    simpa only [edgePartition_seed,edgePartition_major] using h.1
  have hh' := (P.edgePartition hG hF).injective hh
  cases hh'

 theorem decorated_minor_major_not_adj (c : Component G F) (f : (componentGraph G F c).edgeSet)
    (i : Fin (k (seedEdge G F c f))) (e : P.Major) (j : Fin (P.MajorLength hF k e)) :
    ¬(P.decoratedGraph hF k).Adj (.inl ⟨c,.inr ⟨f,i⟩⟩) (.inr ⟨e,j⟩) := by
  rintro (⟨h,_⟩ | ⟨h,_⟩)
  · exact interior_ne_old k c _ f i (P.parentPort e) h
  · exact interior_ne_old k c _ f i (P.childPort e) h

end Cut
end ExactPath.ComponentSubdivision
