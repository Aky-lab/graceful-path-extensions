import ExactPath.ClassIndexChainTrunk

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Inverse change of coordinates from a graceful cut to independent class
indices: the upper class is reflected, not merely shifted. -/
def AlphaLabeling.indexVertex (f : AlphaLabeling G n) :
    V ≃ (Fin f.cut ⊕ Fin (n+1-f.cut)) :=
  (f.label.trans (finCongr (by have := f.cut_le; omega))).trans
    (classRankEquiv f.cut (n+1-f.cut)).symm

 theorem AlphaLabeling.indexVertex_rank (f : AlphaLabeling G n) (x : V) :
    (classRankEquiv f.cut (n+1-f.cut) (f.indexVertex x)).val = (f.label x).val := by
  simp [AlphaLabeling.indexVertex]

 theorem AlphaLabeling.indexVertex_cross (f : AlphaLabeling G n) {x y : V}
    (h : G.Adj x y) : (f.indexVertex x).isLeft ≠ (f.indexVertex y).isLeft := by
  have hx := f.indexVertex_rank x
  have hy := f.indexVertex_rank y
  have hc := f.cross h
  have hcut := f.cut_le
  cases hxx : f.indexVertex x with
  | inl i =>
    cases hyy : f.indexVertex y with
    | inl j =>
      simp [hxx, hyy] at hx hy ⊢
      have := i.isLt
      have := j.isLt
      omega
    | inr j => simp
  | inr i =>
    cases hyy : f.indexVertex y with
    | inl j => simp
    | inr j =>
      simp [hxx, hyy] at hx hy ⊢
      have := i.isLt
      have := j.isLt
      omega

/-- Every ordinary alpha labeling gives an exact class-index alpha labeling,
retaining the original actual vertex and edge bijections. -/
def AlphaLabeling.toAlphaIndexing (f : AlphaLabeling G n) :
    AlphaIndexing G f.cut (n+1-f.cut) where
  nonempty := by have := f.cut_le; omega
  vertex := f.indexVertex
  colors := (f.colors.trans Fin.revPerm).trans (finCongr (by have := f.cut_le; omega))
  cross := by intro x y h; exact f.indexVertex_cross h
  edge_sum := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hc := f.indexVertex_cross (show G.Adj x y from he)
      have hx := f.indexVertex_rank x
      have hy := f.indexVertex_rank y
      have hed := f.edge_length ⟨s(x,y), he⟩
      have hc' := (f.colors ⟨s(x,y), he⟩).isLt
      have hcut := f.cut_le
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        Fin.revPerm_apply, Fin.val_rev, edgeSum_mk]
      cases hxx : f.indexVertex x with
      | inl i =>
        cases hyy : f.indexVertex y with
        | inl j => simp [hxx, hyy] at hc
        | inr j =>
          simp [hxx, hyy] at hx hy
          simp [classIndex]
          simp only [edgeLength_mk, Nat.dist] at hed
          have := i.isLt
          have := j.isLt
          omega
      | inr i =>
        cases hyy : f.indexVertex y with
        | inl j =>
          simp [hxx, hyy] at hx hy
          simp [classIndex]
          simp only [edgeLength_mk, Nat.dist] at hed
          have := i.isLt
          have := j.isLt
          omega
        | inr j => simp [hxx, hyy] at hc

/-- The ordinary and class-index formulations of alpha are equivalent. -/
theorem alpha_iff_exists_indexing : Alpha G ↔ ∃ a b, Nonempty (AlphaIndexing G a b) := by
  constructor
  · rintro ⟨n, ⟨f⟩⟩
    exact ⟨f.cut, n+1-f.cut, ⟨f.toAlphaIndexing⟩⟩
  · rintro ⟨a, b, ⟨f⟩⟩
    exact f.alpha

end ExactPath
