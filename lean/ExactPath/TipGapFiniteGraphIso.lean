import ExactPath.TipGapFiniteGraph

namespace ExactPath.TipGap.Finite

theorem codeGraph_adj {n : ℕ} {p : ParentCode n} (hp : GoodParent p) (x y : Fin (n+1)) :
    (codeGraph p).Adj x y ↔ ∃ i, (p i=x ∧ i.succ=y) ∨ (p i=y ∧ i.succ=x) := by
  constructor
  · rintro ⟨⟨i,hi⟩,_⟩
    exact ⟨i,Sym2.eq_iff.mp hi⟩
  · rintro ⟨i,h⟩
    refine ⟨⟨i,Sym2.eq_iff.mpr h⟩,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact parent_ne_child hp i
    · exact (parent_ne_child hp i).symm

theorem appendGraph_old {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r x y : Fin (n+1)) :
    (codeGraph (appendParent p r)).Adj x.castSucc y.castSucc ↔ (codeGraph p).Adj x y := by
  rw [codeGraph_adj (good_appendParent hp r),Fin.exists_fin_succ',codeGraph_adj hp]
  simp [-Fin.castSucc_succ,Fin.succ_castSucc,ne_comm]

theorem appendGraph_cross {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r x : Fin (n+1)) :
    (codeGraph (appendParent p r)).Adj x.castSucc (Fin.last (n+1)) ↔ x=r := by
  rw [codeGraph_adj (good_appendParent hp r),Fin.exists_fin_succ']
  simp [-Fin.castSucc_succ,Fin.succ_castSucc,eq_comm]

/-- The encoded append operation is the actual graph operation of adjoining
one leaf. This is the graph-level link used by the rooted enumeration proof. -/
def appendGraphIso {n : ℕ} {p : ParentCode n} (hp : GoodParent p) (r : Fin (n+1)) :
    bridgeGraph (codeGraph p) (⊥ : SimpleGraph (Fin 1)) r 0 ≃g
      codeGraph (appendParent p r) where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · simpa only [finSumFinEquiv_apply_left,bridgeGraph_adj_inl] using appendGraph_old hp r x y
    · fin_cases y
      simpa using appendGraph_cross hp r x
    · fin_cases x
      simpa [SimpleGraph.adj_comm] using appendGraph_cross hp r y
    · fin_cases x
      fin_cases y
      simp

@[simp] theorem appendGraphIso_old {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r v : Fin (n+1)) : appendGraphIso hp r (.inl v) = v.castSucc := rfl
@[simp] theorem appendGraphIso_new {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) : appendGraphIso hp r (.inr 0) = Fin.last (n+1) := by
  apply Fin.ext
  simp [appendGraphIso]

end ExactPath.TipGap.Finite
