import ExactPath.ComponentQuotientTree

/-! # Literal simultaneous subdivisions, indexed by actual original edges -/
namespace ExactPath.ComponentSubdivision

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- An orientation of actual unordered edges, used only to name path positions. -/
structure Orientation where
  left : G.edgeSet → V
  right : G.edgeSet → V
  endpoints : ∀ e, s(left e,right e) = e.val

noncomputable def canonicalOrientation : Orientation G where
  left e := e.val.out.1
  right e := e.val.out.2
  endpoints e := e.val.out_eq

variable (O : Orientation G) (k : G.edgeSet → ℕ)

abbrev Vertex := V ⊕ (Σ e : G.edgeSet, Fin (k e))

/-- Old vertices and each actual edge's strictly internal vertices have separate
literal identities. `k e` counts internal vertices, not edges. -/
def graph : SimpleGraph (Vertex G k) where
  Adj x y := match x,y with
    | .inl x,.inl y => ∃ e, k e = 0 ∧ s(x,y) = e.val
    | .inl x,.inr y => (x = O.left y.1 ∧ y.2.val = 0) ∨
        (x = O.right y.1 ∧ y.2.val + 1 = k y.1)
    | .inr x,.inl y => (y = O.left x.1 ∧ x.2.val = 0) ∨
        (y = O.right x.1 ∧ x.2.val + 1 = k x.1)
    | .inr x,.inr y => x.1 = y.1 ∧ (x.2.val+1=y.2.val ∨ y.2.val+1=x.2.val)
  symm := by
    intro x y h
    cases x with
    | inl x => cases y with
      | inl y => obtain ⟨e,he,hxy⟩ := h; exact ⟨e,he,(Sym2.eq_swap).trans hxy⟩
      | inr y => exact h
    | inr x => cases y with
      | inl y => exact h
      | inr y => exact ⟨h.1.symm,h.2.symm⟩
  loopless := ⟨by
    intro x h
    cases x with
    | inl x =>
      obtain ⟨e,_,he⟩ := h
      exact G.not_isDiag_of_mem_edgeSet e.property (he ▸ (Sym2.mk_isDiag_iff.mpr rfl))
    | inr x => rcases h.2 with h | h <;> omega⟩

abbrev Token := Σ e : G.edgeSet, Fin (k e + 1)

noncomputable def tokenLeft (t : Token G k) : Vertex G k := by
  classical
  exact if h : t.2.val = 0 then .inl (O.left t.1)
    else .inr ⟨t.1,⟨t.2.val-1,by have := t.2.isLt; omega⟩⟩

noncomputable def tokenRight (t : Token G k) : Vertex G k := by
  classical
  exact if h : t.2.val = k t.1 then .inl (O.right t.1)
    else .inr ⟨t.1,⟨t.2.val,by have := t.2.isLt; omega⟩⟩

 theorem token_adj (t : Token G k) :
    (graph G O k).Adj (tokenLeft G O k t) (tokenRight G O k t) := by
  classical
  rcases t with ⟨e,j⟩
  dsimp only [tokenLeft,tokenRight]
  split_ifs with hz hk hk
  · exact ⟨e,by omega,O.endpoints e⟩
  · exact Or.inl ⟨rfl,hz⟩
  · exact Or.inr ⟨rfl,by dsimp only; have := j.isLt; omega⟩
  · exact ⟨rfl,Or.inl (by dsimp only; have := j.isLt; omega)⟩

noncomputable def tokenEdge (t : Token G k) : (graph G O k).edgeSet :=
  ⟨s(tokenLeft G O k t,tokenRight G O k t),token_adj G O k t⟩

 theorem tokenEdge_surjective : Function.Surjective (tokenEdge G O k) := by
  classical
  suffices ∀ x y, (graph G O k).Adj x y → ∃ t : Token G k,
      s(tokenLeft G O k t,tokenRight G O k t) = s(x,y) by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => obtain ⟨t,ht⟩ := this x y he; exact ⟨t,Subtype.ext ht⟩
  have cross : ∀ (x : V) (e : G.edgeSet) (j : Fin (k e)),
      (graph G O k).Adj (.inl x) (.inr ⟨e,j⟩) → ∃ t : Token G k,
        s(tokenLeft G O k t,tokenRight G O k t) = s(.inl x,.inr ⟨e,j⟩) := by
    intro x e j h
    change (x = O.left e ∧ j.val = 0) ∨ (x = O.right e ∧ j.val+1 = k e) at h
    rcases h with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
    · refine ⟨⟨e,⟨0,Nat.succ_pos _⟩⟩,?_⟩
      have hk : k e ≠ 0 := by have := j.isLt; omega
      simp only [tokenLeft,tokenRight,dif_pos rfl,dif_neg (Ne.symm hk)]
      congr 3
      exact Fin.ext hj.symm
    · refine ⟨⟨e,Fin.last (k e)⟩,?_⟩
      have hk : k e ≠ 0 := by have := j.isLt; omega
      simp only [tokenLeft,tokenRight,Fin.val_last,dif_neg hk,dif_pos rfl]
      apply Sym2.eq_iff.mpr
      right
      refine ⟨?_,rfl⟩
      congr 2
      apply Fin.ext
      dsimp
      omega
  intro x y h
  cases x with
  | inl x => cases y with
    | inl y =>
      obtain ⟨e,he,heq⟩ := h
      refine ⟨⟨e,⟨0,Nat.succ_pos _⟩⟩,?_⟩
      simpa [tokenLeft,tokenRight,he] using
        congrArg (Sym2.map (Sum.inl : V → Vertex G k)) ((O.endpoints e).trans heq.symm)
    | inr y => exact cross x y.1 y.2 h
  | inr x => cases y with
    | inl y =>
      obtain ⟨t,ht⟩ := cross y x.1 x.2 h
      exact ⟨t,ht.trans Sym2.eq_swap⟩
    | inr y =>
      rcases x with ⟨e,i⟩
      rcases y with ⟨f,j⟩
      obtain ⟨hef,hij⟩ := h
      change e=f at hef
      subst f
      have step : ∀ a b : Fin (k e), a.val+1=b.val → ∃ t : Token G k,
          s(tokenLeft G O k t,tokenRight G O k t)=s(.inr ⟨e,a⟩,.inr ⟨e,b⟩) := by
        intro a b hab
        refine ⟨⟨e,⟨b.val,by have := b.isLt; omega⟩⟩,?_⟩
        have hb0 : b.val ≠ 0 := by omega
        have hbk : b.val ≠ k e := by have := b.isLt; omega
        simp only [tokenLeft,tokenRight,dif_neg hb0,dif_neg hbk]
        congr 3
        apply Fin.ext
        dsimp
        omega
      rcases hij with hij | hij
      · exact step i j hij
      · obtain ⟨t,ht⟩ := step j i hij
        exact ⟨t,ht.trans Sym2.eq_swap⟩

end ExactPath.ComponentSubdivision
