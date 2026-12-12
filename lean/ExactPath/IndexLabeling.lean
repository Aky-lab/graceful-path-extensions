import ExactPath.Transform
import Mathlib.Logic.Equiv.Fin.Basic

namespace ExactPath

universe u

/-- The within-class index; the two classes have independent zero-based ranks. -/
def classIndex {a b : ℕ} : Fin a ⊕ Fin b → ℕ := Sum.elim Fin.val Fin.val

def edgeSum {V : Type u} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => f x + f y, fun _ _ => Nat.add_comm _ _⟩

@[simp] theorem edgeSum_mk {V : Type u} (f : V → ℕ) (x y : V) :
    edgeSum f s(x, y) = f x + f y := rfl

/-- The sum form of an alpha labeling, retaining every actual edge identity. -/
structure AlphaIndexing {V : Type u} (G : SimpleGraph V) (a b : ℕ) where
  nonempty : 0 < a + b
  vertex : V ≃ (Fin a ⊕ Fin b)
  colors : G.edgeSet ≃ Fin (a + b - 1)
  cross : ∀ ⦃x y⦄, G.Adj x y → (vertex x).isLeft ≠ (vertex y).isLeft
  edge_sum : ∀ e : G.edgeSet,
    edgeSum (fun x => classIndex (vertex x)) e.val = (colors e).val

/-- Turn class indices into ordinary ranks by reflecting the high class. -/
def classRankEquiv (a b : ℕ) : (Fin a ⊕ Fin b) ≃ Fin (a + b) :=
  (Equiv.sumCongr (Equiv.refl (Fin a)) Fin.revPerm).trans finSumFinEquiv

@[simp] theorem classRank_inl {a b : ℕ} (i : Fin a) :
    (classRankEquiv a b (.inl i)).val = i.val := rfl

@[simp] theorem classRank_inr {a b : ℕ} (i : Fin b) :
    (classRankEquiv a b (.inr i)).val = a + b - 1 - i.val := by
  simp only [classRankEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inr, finSumFinEquiv_apply_right]
  simp only [Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev]
  have hi := i.isLt
  omega

namespace AlphaIndexing

variable {V : Type u} {G : SimpleGraph V} {a b : ℕ}

def rankEquiv (f : AlphaIndexing G a b) : V ≃ Fin (a + b - 1 + 1) :=
  (f.vertex.trans (classRankEquiv a b)).trans
    (finCongr (by have := f.nonempty; omega))

@[simp] theorem rankEquiv_val (f : AlphaIndexing G a b) (x : V) :
    (f.rankEquiv x).val = (classRankEquiv a b (f.vertex x)).val := rfl

theorem rank_difference (f : AlphaIndexing G a b) {x y : V} (h : G.Adj x y) :
    Nat.dist (f.rankEquiv x).val (f.rankEquiv y).val =
      a + b - 1 - (classIndex (f.vertex x) + classIndex (f.vertex y)) := by
  have hc := f.cross h
  simp only [rankEquiv_val]
  cases hx : f.vertex x with
  | inl i =>
    cases hy : f.vertex y with
    | inl j => simp [hx, hy] at hc
    | inr j =>
      simp only [classRank_inl, classRank_inr, classIndex, Sum.elim_inl, Sum.elim_inr,
        Nat.dist]
      have hi := i.isLt
      have hj := j.isLt
      omega
  | inr i =>
    cases hy : f.vertex y with
    | inl j =>
      simp only [classRank_inl, classRank_inr, classIndex, Sum.elim_inl, Sum.elim_inr,
        Nat.dist]
      have hi := i.isLt
      have hj := j.isLt
      omega
    | inr j => simp [hx, hy] at hc

def toAlphaLabeling (f : AlphaIndexing G a b) : AlphaLabeling G (a + b - 1) where
  label := f.rankEquiv
  colors := f.colors.trans Fin.revPerm
  edge_length e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := by simpa using he
      change Nat.dist (f.rankEquiv x).val (f.rankEquiv y).val =
        (Fin.revPerm (f.colors ⟨s(x, y), he⟩)).val + 1
      rw [f.rank_difference hxy]
      have hs := f.edge_sum ⟨s(x, y), he⟩
      simp only [edgeSum_mk] at hs
      have hc := (f.colors ⟨s(x, y), he⟩).isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
  cut := a
  cut_le := by have := f.nonempty; omega
  cross x y h := by
    have hc := f.cross h
    simp only [rankEquiv_val]
    cases hx : f.vertex x with
    | inl i =>
      cases hy : f.vertex y with
      | inl j => simp [hx, hy] at hc
      | inr j =>
        left
        simp only [classRank_inl, classRank_inr]
        have hi := i.isLt
        have hj := j.isLt
        omega
    | inr i =>
      cases hy : f.vertex y with
      | inl j =>
        right
        simp only [classRank_inl, classRank_inr]
        have hi := i.isLt
        have hj := j.isLt
        omega
      | inr j => simp [hx, hy] at hc

theorem alpha (f : AlphaIndexing G a b) : Alpha G :=
  ⟨a + b - 1, ⟨f.toAlphaLabeling⟩⟩

end AlphaIndexing

end ExactPath
