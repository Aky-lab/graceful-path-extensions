import ExactPath.SpiderAmalgamationGraph

namespace ExactPath.SpiderAmalgamation
universe u v
variable {V : Type u} {W : Type v}

 theorem left_eq_right (r x : V) (w y : W) :
    (Sum.inl x : Vertex V W w)=right r w y ↔ y=w ∧ x=r := by
  classical
  by_cases h : y=w <;> simp [right,h]

 theorem right_eq_right (r : V) (w y : W) (z : {y:W // y≠w}) :
    (Sum.inr z : Vertex V W w)=right r w y ↔ y=z.val := by
  classical
  by_cases h : y=w
  · subst y; simp [right,z.property,Ne.symm z.property]
  · rw [right,dif_neg h]
    simp only [Sum.inr.injEq]
    constructor
    · intro he; exact (congrArg Subtype.val he).symm
    · intro he; apply Subtype.ext; exact he.symm

 theorem adj_iff (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W)
    (x y : Vertex V W w) :
    (graph G H r w).Adj x y ↔
      (∃ a b, G.Adj a b ∧ x=Sum.inl a ∧ y=Sum.inl b) ∨
      (∃ a b, H.Adj a b ∧ x=right r w a ∧ y=right r w b) := by
  change s(x,y) ∈ (graph G H r w).edgeSet ↔ _
  rw [edgeSet]
  constructor
  · rintro ⟨e,he⟩
    cases e with
    | inl e =>
      rcases e with ⟨e,he'⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [endpoints,Sym2.map_mk,Sym2.eq_iff] at he
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨a,b,he',rfl,rfl⟩
        · exact Or.inl ⟨b,a,G.adj_symm he',rfl,rfl⟩
    | inr e =>
      rcases e with ⟨e,he'⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [endpoints,Sym2.map_mk,Sym2.eq_iff] at he
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inr ⟨a,b,he',rfl,rfl⟩
        · exact Or.inr ⟨b,a,H.adj_symm he',rfl,rfl⟩
  · rintro (⟨a,b,hab,rfl,rfl⟩ | ⟨a,b,hab,rfl,rfl⟩)
    · exact ⟨.inl ⟨s(a,b),hab⟩,rfl⟩
    · exact ⟨.inr ⟨s(a,b),hab⟩,rfl⟩

@[simp] theorem adj_left (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W)
    (x y : V) : (graph G H r w).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  rw [adj_iff]
  simp only [Sum.inl.injEq,left_eq_right]
  constructor
  · rintro (⟨a,b,hab,rfl,rfl⟩ | ⟨a,b,hab,ha,hb⟩)
    · exact hab
    · obtain ⟨rfl,_⟩ := ha
      obtain ⟨rfl,_⟩ := hb
      exact False.elim (H.ne_of_adj hab rfl)
  · intro h
    exact Or.inl ⟨x,y,h,rfl,rfl⟩

@[simp] theorem adj_cross (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W)
    (x : V) (y : {y:W // y≠w}) :
    (graph G H r w).Adj (.inl x) (.inr y) ↔ x=r ∧ H.Adj w y.val := by
  rw [adj_iff]
  simp only [Sum.inl.injEq,Sum.inr_ne_inl,and_false,exists_false,false_or,
    left_eq_right,right_eq_right]
  constructor
  · rintro ⟨a,b,hab,⟨rfl,hx⟩,rfl⟩
    exact ⟨hx,hab⟩
  · rintro ⟨rfl,h⟩
    exact ⟨w,y.val,h,⟨rfl,rfl⟩,rfl⟩

@[simp] theorem adj_right (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (w : W)
    (x y : {y:W // y≠w}) :
    (graph G H r w).Adj (.inr x) (.inr y) ↔ H.Adj x.val y.val := by
  rw [adj_iff]
  simp only [Sum.inr_ne_inl,and_false,exists_false,false_or,right_eq_right]
  constructor
  · rintro ⟨a,b,hab,rfl,rfl⟩; exact hab
  · intro h; exact ⟨x.val,y.val,h,rfl,rfl⟩

end ExactPath.SpiderAmalgamation
