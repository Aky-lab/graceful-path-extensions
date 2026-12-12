import ExactPath.DecoratedContractionInflation

namespace ExactPath.DecoratedContraction
universe u v
variable {I : Type u} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (V : I → Type v) (G : ∀ i,SimpleGraph (V i))
    (parentPort : ∀ e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀ e : {i : I // i≠root},V e.val)
    (length : {i : I // i≠root} → ℕ) (positive : ∀ e,0<length e)

abbrev SpineVertex := Vertex (fun _ : I => PUnit.{1}) length

def spine := graph E (fun _ => PUnit.{1}) (fun _ => ⊥) (fun _ => PUnit.unit) (fun _ => PUnit.unit) length

def sourceFiber : SpineVertex length → Type v
  | .inl x => V x.1
  | .inr _ => PUnit

def sourceFiberGraph : ∀x,SimpleGraph (sourceFiber V length x)
  | .inl x => G x.1
  | .inr _ => ⊥

include positive in
 theorem spine_no_old (x y : Σi : I,PUnit.{1}) : ¬(spine E length).Adj (.inl x) (.inl y) := by
  rintro (⟨_,h⟩ | ⟨e,h,_,_⟩ | ⟨e,h,_,_⟩)
  · exact h.elim
  all_goals have := positive e; omega

 theorem parent_ne_child (e : {i : I // i≠root}) : E.parent e.val≠e.val := by
  intro he
  have hh := E.parent_lt e.val e.property
  rw [he] at hh
  omega

noncomputable def sourcePort : ∀x y,(spine E length).Adj x y → sourceFiber V length x := by
  classical
  intro x y h
  cases x with
  | inr x => exact PUnit.unit
  | inl x =>
    cases y with
    | inl y => exact (spine_no_old E length positive x y h).elim
    | inr y =>
      have hi : x.1=E.parent y.1.val ∨ x.1=y.1.val := by
        rcases h with ⟨hx,_⟩ | ⟨hx,_⟩
        · exact Or.inl (congrArg Sigma.fst hx)
        · exact Or.inr (congrArg Sigma.fst hx)
      change V x.1
      by_cases hc : x.1=y.1.val
      · exact hc.symm ▸ childPort y.1
      · exact (hi.resolve_right hc).symm ▸ parentPort y.1

/-- The actual source vertex IDs, not an abstract equal-cardinality copy. -/
def sourceVertexEquiv : (Σx,sourceFiber V length x) ≃ Vertex V length where
  toFun
    | ⟨.inl x,v⟩ => .inl ⟨x.1,v⟩
    | ⟨.inr x,_⟩ => .inr x
  invFun
    | .inl x => ⟨.inl ⟨x.1,PUnit.unit⟩,x.2⟩
    | .inr x => ⟨.inr x,PUnit.unit⟩
  left_inv := by
    rintro ⟨x,v⟩
    cases x with
    | inl x => rcases x with ⟨i,u⟩; cases u; rfl
    | inr x => cases v; rfl
  right_inv := by intro x; cases x <;> rfl

 theorem sourcePort_child (e : {i : I // i≠root}) (j : Fin (length e))
    (h : (spine E length).Adj (.inl ⟨e.val,PUnit.unit⟩) (.inr ⟨e,j⟩)) :
    sourcePort E V parentPort childPort length positive _ _ h=childPort e := by
  simp [sourcePort]

 theorem sourcePort_parent (e : {i : I // i≠root}) (j : Fin (length e))
    (h : (spine E length).Adj (.inl ⟨E.parent e.val,PUnit.unit⟩) (.inr ⟨e,j⟩)) :
    sourcePort E V parentPort childPort length positive _ _ h=parentPort e := by
  simp [sourcePort,parent_ne_child E e]

 theorem source_old_new (x : Σi,V i) (e : {i : I // i≠root}) (j : Fin (length e)) :
    (graph E V G parentPort childPort length).Adj (.inl x) (.inr ⟨e,j⟩) ↔
    ∃ h : (spine E length).Adj (.inl ⟨x.1,PUnit.unit⟩) (.inr ⟨e,j⟩),
      x.2=sourcePort E V parentPort childPort length positive _ _ h := by
  constructor
  · rintro (⟨hx,hj⟩ | ⟨hx,hj⟩)
    · subst x
      let h : (spine E length).Adj (.inl ⟨E.parent e.val,PUnit.unit⟩) (.inr ⟨e,j⟩) := Or.inl ⟨rfl,hj⟩
      exact ⟨h,(sourcePort_parent E V parentPort childPort length positive e j h).symm⟩
    · subst x
      let h : (spine E length).Adj (.inl ⟨e.val,PUnit.unit⟩) (.inr ⟨e,j⟩) := Or.inr ⟨rfl,hj⟩
      exact ⟨h,(sourcePort_child E V parentPort childPort length positive e j h).symm⟩
  · rintro ⟨h,ha⟩
    rcases x with ⟨i,a⟩
    rcases h with ⟨hx,hj⟩ | ⟨hx,hj⟩
    · have hi := congrArg Sigma.fst hx
      change i=E.parent e.val at hi
      subst i
      left
      refine ⟨?_,hj⟩
      have he := sourcePort_parent E V parentPort childPort length positive e j (Or.inl ⟨hx,hj⟩)
      dsimp only at ha
      exact congrArg (Sigma.mk _) (ha.trans he)
    · have hi := congrArg Sigma.fst hx
      change i=e.val at hi
      subst i
      right
      refine ⟨?_,hj⟩
      have he := sourcePort_child E V parentPort childPort length positive e j (Or.inr ⟨hx,hj⟩)
      dsimp only at ha
      exact congrArg (Sigma.mk _) (ha.trans he)

/-- The decorated singleton spine is exactly the independently defined graph
of original seeds and requested connector interiors. -/
noncomputable def sourceIso :
    inflate (spine E length) (sourceFiber V length) (sourceFiberGraph V G length)
      (sourcePort E V parentPort childPort length positive) ≃g graph E V G parentPort childPort length where
  toEquiv := sourceVertexEquiv V length
  map_rel_iff' := by
    rintro ⟨x,a⟩ ⟨y,b⟩
    cases x with
    | inl x =>
      rcases x with ⟨i,u⟩
      cases u
      cases y with
      | inl y =>
        rcases y with ⟨j,u⟩
        cases u
        constructor
        · rintro (⟨h,ha⟩ | ⟨e,he,_,_⟩ | ⟨e,he,_,_⟩)
          · change i=j at h
            subst j
            exact Or.inl ⟨rfl,ha⟩
          all_goals have := positive e; omega
        · rintro (⟨h,ha⟩ | ⟨h,_,_⟩)
          · have hi : i=j := congrArg Sigma.fst (Sum.inl.inj h)
            subst j
            exact Or.inl ⟨rfl,ha⟩
          · exact (spine_no_old E length positive _ _ h).elim
      | inr y =>
        rcases y with ⟨e,j⟩
        cases b
        change (graph E V G parentPort childPort length).Adj (.inl ⟨i,a⟩) (.inr ⟨e,j⟩) ↔ _
        rw [source_old_new E V G parentPort childPort length positive]
        constructor
        · rintro ⟨h,ha⟩
          exact Or.inr ⟨h,ha,rfl⟩
        · rintro (⟨h,_⟩ | ⟨h,ha,_⟩)
          · cases h
          · exact ⟨h,ha⟩
    | inr x =>
      rcases x with ⟨e,i⟩
      cases a
      cases y with
      | inl y =>
        rcases y with ⟨j,u⟩
        cases u
        change (graph E V G parentPort childPort length).Adj (.inr ⟨e,i⟩) (.inl ⟨j,b⟩) ↔ _
        rw [(graph E V G parentPort childPort length).adj_comm,
          source_old_new E V G parentPort childPort length positive]
        constructor
        · rintro ⟨h,hb⟩
          exact Or.inr ⟨h.symm,rfl,hb⟩
        · rintro (⟨h,_⟩ | ⟨h,_,hb⟩)
          · cases h
          · exact ⟨h.symm,hb⟩
      | inr y =>
        rcases y with ⟨f,j⟩
        cases b
        constructor
        · intro h
          exact Or.inr ⟨h,rfl,rfl⟩
        · rintro (⟨_,ha⟩ | ⟨h,_,_⟩)
          · exact ha.elim
          · exact h

end ExactPath.DecoratedContraction
