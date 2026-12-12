import ExactPath.ClassIndexChain

/-! The graph-level extreme-port facts used in the three-tip obstruction.
These facts quantify over every alpha indexing, with arbitrary class sizes. -/
namespace ExactPath.TipGap

variable {V : Type*} {G : SimpleGraph V} {a b : ℕ}

theorem equal_vertex_of_color_index (f : AlphaIndexing G a b) {x y : V}
    (hc : (f.vertex x).isLeft = (f.vertex y).isLeft)
    (hi : classIndex (f.vertex x) = classIndex (f.vertex y)) : x = y := by
  apply f.vertex.injective
  cases hx : f.vertex x with
  | inl i =>
    cases hy : f.vertex y with
    | inl j =>
      simp only [hx, hy, classIndex, Sum.elim_inl] at hi
      exact congrArg Sum.inl (Fin.ext hi)
    | inr j => simp [hx, hy] at hc
  | inr i =>
    cases hy : f.vertex y with
    | inl j => simp [hx, hy] at hc
    | inr j =>
      simp only [hx, hy, classIndex, Sum.elim_inr] at hi
      exact congrArg Sum.inr (Fin.ext hi)

/-- Every zero-index vertex in a nontrivial alpha graph has a zero-index
neighbor. The zero edge and class injectivity force that neighbor. -/
theorem zero_has_zero_neighbor (f : AlphaIndexing G a b) (hn : 2 ≤ a+b)
    (r : V) (hr : classIndex (f.vertex r) = 0) :
    ∃ u, G.Adj r u ∧ classIndex (f.vertex u) = 0 := by
  obtain ⟨⟨e, he⟩, hc⟩ := f.colors.surjective ⟨0, by omega⟩
  have hs := f.edge_sum ⟨e, he⟩
  rw [hc] at hs
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : G.Adj x y := he
    simp only [edgeSum_mk] at hs
    have hx : classIndex (f.vertex x) = 0 := by omega
    have hy : classIndex (f.vertex y) = 0 := by omega
    by_cases hcx : (f.vertex r).isLeft = (f.vertex x).isLeft
    · have eq := equal_vertex_of_color_index f hcx (hr.trans hx.symm)
      exact ⟨y, eq.symm ▸ hxy, hy⟩
    · have hcy : (f.vertex r).isLeft = (f.vertex y).isLeft := by
        have hop := f.cross hxy
        cases hcr : (f.vertex r).isLeft <;> cases hcxx : (f.vertex x).isLeft <;>
          cases hcyy : (f.vertex y).isLeft <;> simp_all
      have eq := equal_vertex_of_color_index f hcy (hr.trans hy.symm)
      exact ⟨x, eq.symm ▸ hxy.symm, hx⟩

/-- In particular, the unique neighbor of a first-index leaf is first in its
own class. No graceful/alpha order is fixed in advance. -/
theorem zero_leaf_neighbor (f : AlphaIndexing G a b) (hn : 2 ≤ a+b)
    (r u : V) (hr : classIndex (f.vertex r) = 0)
    (leaf : ∀ v, G.Adj r v → v = u) : classIndex (f.vertex u) = 0 := by
  obtain ⟨v, hv, hz⟩ := zero_has_zero_neighbor f hn r hr
  simpa only [leaf v hv] using hz

/-- A class cannot have a distinct vertex while one of its members is both
first and last. This is the final obstruction after the two marked legs peel. -/
theorem first_last_unique (f : AlphaIndexing G a b) {r v : V}
    (first : classIndex (f.vertex r) = 0)
    (last : classDeficit (f.vertex r) = 0)
    (same : (f.vertex r).isLeft = (f.vertex v).isLeft) : r = v := by
  apply equal_vertex_of_color_index f same
  cases hr : f.vertex r with
  | inl i =>
    cases hv : f.vertex v with
    | inl j =>
      simp only [hr, hv, classIndex, classDeficit, Sum.elim_inl] at *
      have := i.isLt
      have := j.isLt
      omega
    | inr j => simp [hr, hv] at same
  | inr i =>
    cases hv : f.vertex v with
    | inl j => simp [hr, hv] at same
    | inr j =>
      simp only [hr, hv, classIndex, classDeficit, Sum.elim_inr] at *
      have := i.isLt
      have := j.isLt
      omega

/-- Simultaneously reverse both class orders and all edge-sum indices. -/
def reverseIndexing (f : AlphaIndexing G a b) : AlphaIndexing G a b where
  nonempty := f.nonempty
  vertex := f.vertex.trans (Fin.revPerm.sumCongr Fin.revPerm)
  colors := f.colors.trans Fin.revPerm
  cross := by
    intro x y h
    have hc := f.cross h
    cases hx : f.vertex x <;> cases hy : f.vertex y <;> simp_all
  edge_sum := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hs := f.edge_sum ⟨s(x,y),he⟩
      have hc := f.cross (show G.Adj x y from he)
      cases hx : f.vertex x with
      | inl i =>
        cases hy : f.vertex y with
        | inl j => simp [hx,hy] at hc
        | inr j =>
          simp only [edgeSum_mk, hx, hy, classIndex, Sum.elim_inl, Sum.elim_inr] at hs
          simp only [edgeSum_mk, Equiv.trans_apply, Equiv.sumCongr_apply,
            hx, hy, Sum.map_inl, Sum.map_inr, classIndex, Sum.elim_inl, Sum.elim_inr,
            Fin.revPerm_apply, Fin.val_rev]
          have := i.isLt
          have := j.isLt
          have := (f.colors ⟨s(x,y),he⟩).isLt
          omega
      | inr i =>
        cases hy : f.vertex y with
        | inl j =>
          simp only [edgeSum_mk, hx, hy, classIndex, Sum.elim_inl, Sum.elim_inr] at hs
          simp only [edgeSum_mk, Equiv.trans_apply, Equiv.sumCongr_apply,
            hx, hy, Sum.map_inl, Sum.map_inr, classIndex, Sum.elim_inl, Sum.elim_inr,
            Fin.revPerm_apply, Fin.val_rev]
          have := i.isLt
          have := j.isLt
          have := (f.colors ⟨s(x,y),he⟩).isLt
          omega
        | inr j => simp [hx,hy] at hc

@[simp] theorem reverseIndexing_index (f : AlphaIndexing G a b) (v : V) :
    classIndex ((reverseIndexing f).vertex v) = classDeficit (f.vertex v) := by
  cases hv : f.vertex v <;> simp [reverseIndexing, hv, classIndex, classDeficit] <;> omega

theorem last_leaf_neighbor (f : AlphaIndexing G a b) (hn : 2 ≤ a+b)
    (r u : V) (hr : classDeficit (f.vertex r) = 0)
    (leaf : ∀ v, G.Adj r v → v = u) : classDeficit (f.vertex u) = 0 := by
  simpa using zero_leaf_neighbor (reverseIndexing f) hn r u (by simpa using hr) leaf

/-- The R4 obstruction with unit marked legs, valid for any length of the third
leg at least two: the first two edges of that leg already force a contradiction.
This does not assert the separate general peeling theorem. -/
theorem two_unit_tips_obstruction (f : AlphaIndexing G a b) (hn : 2 ≤ a+b)
    (r s hub u v : V)
    (rleaf : ∀ w, G.Adj r w → w = hub)
    (sleaf : ∀ w, G.Adj s w → w = hub)
    (hu : G.Adj hub u) (uv : G.Adj u v) (hne : hub ≠ v)
    (first : classIndex (f.vertex r) = 0)
    (last : classDeficit (f.vertex s) = 0) : False := by
  have hf := zero_leaf_neighbor f hn r hub first rleaf
  have hl := last_leaf_neighbor f hn s hub last sleaf
  have hc : (f.vertex hub).isLeft = (f.vertex v).isLeft := by
    have h1 := f.cross hu
    have h2 := f.cross uv
    cases hch : (f.vertex hub).isLeft <;> cases hcu : (f.vertex u).isLeft <;>
      cases hcv : (f.vertex v).isLeft <;> simp_all
  exact hne (first_last_unique f hf hl hc)

end ExactPath.TipGap
