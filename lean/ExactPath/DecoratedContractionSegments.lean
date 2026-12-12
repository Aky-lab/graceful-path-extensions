import ExactPath.DecoratedContractionSource

namespace ExactPath.DecoratedContraction
universe u v
variable {I : Type u} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)
    (length : {i : I // i≠root} → ℕ)

/-- A consecutive ordinary packet is its literal induced source path. -/
def segmentEmbedding (e : {i : I // i≠root}) (start size : ℕ) (hbound : start+size≤length e) :
    SimpleGraph.pathGraph size ↪g graph E V G parentPort childPort length where
  toFun i := .inr ⟨e,⟨start+i.val,by have := i.isLt; omega⟩⟩
  inj' := by
    intro i j h
    have hh := congrArg (fun z : Vertex V length => match z with | .inl _ => 0 | .inr z => z.2.val) h
    apply Fin.ext
    dsimp only at hh
    omega
  map_rel_iff' := by
    intro i j
    change (e=e ∧ (start+i.val+1=start+j.val ∨ start+j.val+1=start+i.val)) ↔ _
    simp only [eq_self_iff_true,true_and,SimpleGraph.pathGraph_adj]
    omega

/-- Parent terminal compounds use the initial connector coordinates and keep
every original seed vertex unchanged. -/
def parentEndEmbedding (e : {i : I // i≠root}) (tail : ℕ) (hle : tail≤length e) :
    pendantGraph (G (E.parent e.val)) (parentPort e) tail ↪g graph E V G parentPort childPort length where
  toFun
    | .inl v => .inl ⟨E.parent e.val,v⟩
    | .inr i => .inr ⟨e,Fin.castLE hle i⟩
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2)
      | inr y => cases h
    | inr x =>
      cases y with
      | inl y => cases h
      | inr y =>
        have hh := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
        exact congrArg Sum.inr (Fin.ext (congrArg (fun z : Fin (length e) => z.val) hh))
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
      cases y with
      | inl y => exact seed_adj E V G parentPort childPort length _ x y
      | inr y =>
        have hn := parent_ne_child E e
        change (((⟨E.parent e.val,x⟩ : Σi,V i)=⟨E.parent e.val,parentPort e⟩ ∧ y.val=0) ∨
          ((⟨E.parent e.val,x⟩ : Σi,V i)=⟨e.val,childPort e⟩ ∧ y.val+1=length e)) ↔ _
        simp [Sigma.mk.inj_iff,hn,pendantGraph,Fin.ext_iff]
    | inr x =>
      cases y with
      | inl y =>
        have hn := parent_ne_child E e
        change (((⟨E.parent e.val,y⟩ : Σi,V i)=⟨E.parent e.val,parentPort e⟩ ∧ x.val=0) ∨
          ((⟨E.parent e.val,y⟩ : Σi,V i)=⟨e.val,childPort e⟩ ∧ x.val+1=length e)) ↔ _
        simp [Sigma.mk.inj_iff,hn,pendantGraph,Fin.ext_iff]
      | inr y =>
        change (e=e ∧ (x.val+1=y.val ∨ y.val+1=x.val)) ↔ _
        simp [pendantGraph,SimpleGraph.pathGraph_adj]

/-- Child terminal compounds use the final connector coordinates in reverse,
so their far tip is exactly the incoming boundary endpoint. -/
def childEndEmbedding (e : {i : I // i≠root}) (tail : ℕ) (hle : tail≤length e) :
    pendantGraph (G e.val) (childPort e) tail ↪g graph E V G parentPort childPort length where
  toFun
    | .inl v => .inl ⟨e.val,v⟩
    | .inr i => .inr ⟨e,(Fin.castLE hle i).rev⟩
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2)
      | inr y => cases h
    | inr x =>
      cases y with
      | inl y => cases h
      | inr y =>
        have hh := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
        have hh' := congrArg Fin.rev hh
        simp only [Fin.rev_rev] at hh'
        exact congrArg Sum.inr (Fin.ext (congrArg (fun z : Fin (length e) => z.val) hh'))
  map_rel_iff' := by
    intro x y
    have hn := parent_ne_child E e
    cases x with
    | inl x =>
      cases y with
      | inl y => exact seed_adj E V G parentPort childPort length _ x y
      | inr y =>
        have hy := y.isLt
        change (((⟨e.val,x⟩ : Σi,V i)=⟨E.parent e.val,parentPort e⟩ ∧ _) ∨
          ((⟨e.val,x⟩ : Σi,V i)=⟨e.val,childPort e⟩ ∧ _)) ↔ _
        simp only [Sigma.mk.inj_iff,Ne.symm hn,false_and,false_or,heq_eq_eq,true_and]
        simp only [Fin.val_rev,Fin.val_castLE,pendantGraph]
        apply and_congr_right
        intro _
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hx := x.isLt
        change (((⟨e.val,y⟩ : Σi,V i)=⟨E.parent e.val,parentPort e⟩ ∧ _) ∨
          ((⟨e.val,y⟩ : Σi,V i)=⟨e.val,childPort e⟩ ∧ _)) ↔ _
        simp only [Sigma.mk.inj_iff,Ne.symm hn,false_and,false_or,heq_eq_eq,true_and]
        simp only [Fin.val_rev,Fin.val_castLE,pendantGraph]
        apply and_congr_right
        intro _
        omega
      | inr y =>
        have hx := x.isLt
        have hy := y.isLt
        change (e=e ∧ (_ ∨ _)) ↔ _
        simp only [true_and,Fin.val_rev,Fin.val_castLE,pendantGraph,SimpleGraph.pathGraph_adj]
        omega

/-- Ordinary packet coordinates occupy exactly their half-open source interval. -/
 theorem segment_range_internal (e : {i : I // i≠root}) (start size : ℕ)
    (hbound : start+size≤length e) (j : Fin (length e)) :
    (.inr ⟨e,j⟩ : Vertex V length) ∈ Set.range
      (segmentEmbedding E V G parentPort childPort length e start size hbound) ↔
      start≤j.val ∧ j.val<start+size := by
  constructor
  · rintro ⟨i,hi⟩
    have hh := congrArg (fun z : Vertex V length => match z with
      | .inl _ => 0 | .inr z => z.2.val) hi
    have hb := i.isLt
    change start+i.val=j.val at hh
    omega
  · rintro ⟨hl,hu⟩
    refine ⟨⟨j.val-start,by omega⟩,?_⟩
    apply congrArg Sum.inr
    apply congrArg (Sigma.mk e)
    apply Fin.ext
    change start+(j.val-start)=j.val
    omega

 theorem parent_range_old (e : {i : I // i≠root}) (tail : ℕ) (hle : tail≤length e)
    (i : I) (v : V i) :
    (.inl ⟨i,v⟩ : Vertex V length) ∈ Set.range
      (parentEndEmbedding E V G parentPort childPort length e tail hle) ↔ i=E.parent e.val := by
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | inl x => exact (congrArg Sigma.fst (Sum.inl.inj hx)).symm
    | inr x => cases hx
  · intro hi
    subst i
    exact ⟨.inl v,rfl⟩

 theorem child_range_old (e : {i : I // i≠root}) (tail : ℕ) (hle : tail≤length e)
    (i : I) (v : V i) :
    (.inl ⟨i,v⟩ : Vertex V length) ∈ Set.range
      (childEndEmbedding E V G parentPort childPort length e tail hle) ↔ i=e.val := by
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | inl x => exact (congrArg Sigma.fst (Sum.inl.inj hx)).symm
    | inr x => cases hx
  · intro hi
    subst i
    exact ⟨.inl v,rfl⟩

 theorem parent_range_internal (e f : {i : I // i≠root}) (tail : ℕ) (hle : tail≤length e)
    (j : Fin (length f)) :
    (.inr ⟨f,j⟩ : Vertex V length) ∈ Set.range
      (parentEndEmbedding E V G parentPort childPort length e tail hle) ↔ f=e ∧ j.val<tail := by
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | inl x => cases hx
    | inr x =>
      have he := congrArg Sigma.fst (Sum.inr.inj hx)
      change e=f at he
      subst f
      have hv := congrArg (fun z : Σf,Fin (length f) => z.2.val) (Sum.inr.inj hx)
      change x.val=j.val at hv
      exact ⟨rfl,by have := x.isLt; omega⟩
  · rintro ⟨hef,hj⟩
    subst f
    refine ⟨.inr ⟨j.val,hj⟩,?_⟩
    rfl

 theorem child_range_internal (e f : {i : I // i≠root}) (tail : ℕ) (hle : tail≤length e)
    (j : Fin (length f)) :
    (.inr ⟨f,j⟩ : Vertex V length) ∈ Set.range
      (childEndEmbedding E V G parentPort childPort length e tail hle) ↔ f=e ∧ length e-tail≤j.val := by
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | inl x => cases hx
    | inr x =>
      have he := congrArg Sigma.fst (Sum.inr.inj hx)
      change e=f at he
      subst f
      have hv := congrArg (fun z : Σf,Fin (length f) => z.2.val) (Sum.inr.inj hx)
      change length e-(x.val+1)=j.val at hv
      exact ⟨rfl,by have := x.isLt; omega⟩
  · rintro ⟨hef,hj⟩
    subst f
    have hb := j.isLt
    refine ⟨.inr ⟨length e-(j.val+1),by omega⟩,?_⟩
    apply congrArg Sum.inr
    apply congrArg (Sigma.mk e)
    apply Fin.ext
    change length e-(length e-(j.val+1)+1)=j.val
    omega

 theorem segment_range_old (e : {i : I // i≠root}) (start size : ℕ)
    (hbound : start+size≤length e) (i : I) (v : V i) :
    ¬(.inl ⟨i,v⟩ : Vertex V length) ∈ Set.range
      (segmentEmbedding E V G parentPort childPort length e start size hbound) := by
  rintro ⟨j,hj⟩
  cases hj

 theorem segment_range_internal_all (e f : {i : I // i≠root}) (start size : ℕ)
    (hbound : start+size≤length e) (j : Fin (length f)) :
    (.inr ⟨f,j⟩ : Vertex V length) ∈ Set.range
      (segmentEmbedding E V G parentPort childPort length e start size hbound) ↔
      f=e ∧ start≤j.val ∧ j.val<start+size := by
  by_cases he : f=e
  · subst f
    simpa using segment_range_internal E V G parentPort childPort length e start size hbound j
  · constructor
    · rintro ⟨x,hx⟩
      have hh := congrArg Sigma.fst (Sum.inr.inj hx)
      exact (he hh.symm).elim
    · exact fun h => (he h.1).elim

end ExactPath.DecoratedContraction
