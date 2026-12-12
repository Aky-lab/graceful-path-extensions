import ExactPath.Transform

namespace ExactPath

def bandReverse (n c : ℕ) (hc : c ≤ n + 1) (x : Fin (n + 1)) : Fin (n + 1) :=
  ⟨if x.val < c then c - 1 - x.val else c + n - x.val, by
    have hx := x.isLt
    split <;> omega⟩

@[simp] theorem bandReverse_val (n c : ℕ) (hc : c ≤ n + 1) (x : Fin (n + 1)) :
    (bandReverse n c hc x).val = if x.val < c then c - 1 - x.val else c + n - x.val := rfl

theorem bandReverse_side (n c : ℕ) (hc : c ≤ n + 1) (x : Fin (n + 1)) :
    (bandReverse n c hc x).val < c ↔ x.val < c := by
  rw [bandReverse_val]
  have hx := x.isLt
  split <;> omega

theorem bandReverse_involutive (n c : ℕ) (hc : c ≤ n + 1) :
    Function.Involutive (bandReverse n c hc) := by
  intro x
  apply Fin.ext
  simp only [bandReverse_val]
  have hx := x.isLt
  split_ifs <;> omega

def bandReverseEquiv (n c : ℕ) (hc : c ≤ n + 1) : Equiv.Perm (Fin (n + 1)) :=
  (bandReverse_involutive n c hc).toPerm _

@[simp] theorem bandReverseEquiv_val (n c : ℕ) (hc : c ≤ n + 1) (x : Fin (n + 1)) :
    (bandReverseEquiv n c hc x).val =
      if x.val < c then c - 1 - x.val else c + n - x.val := rfl

theorem bandReverse_difference (n c : ℕ) (hc : c ≤ n + 1)
    (x y : Fin (n + 1))
    (h : (x.val < c ∧ c ≤ y.val) ∨ (y.val < c ∧ c ≤ x.val)) :
    Nat.dist (bandReverseEquiv n c hc x).val (bandReverseEquiv n c hc y).val =
      n + 1 - Nat.dist x.val y.val := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [bandReverseEquiv_val, Nat.dist]
  split_ifs <;> rcases h with h | h <;> omega

namespace AlphaLabeling

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Reverse each of the two bands internally, without changing the graph or its cut. -/
def invertBands (f : AlphaLabeling G n) : AlphaLabeling G n where
  label := f.label.trans (bandReverseEquiv n f.cut f.cut_le)
  colors := f.colors.trans Fin.revPerm
  edge_length e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := by simpa using he
      have old := f.edge_length ⟨s(x, y), he⟩
      have hcol := (f.colors ⟨s(x, y), he⟩).isLt
      change Nat.dist (bandReverseEquiv n f.cut f.cut_le (f.label x)).val
        (bandReverseEquiv n f.cut f.cut_le (f.label y)).val =
          (Fin.revPerm (f.colors ⟨s(x, y), he⟩)).val + 1
      rw [bandReverse_difference _ _ _ _ _ (f.cross hxy)]
      simp only [edgeLength_mk] at old
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
  cut := f.cut
  cut_le := f.cut_le
  cross x y h := by
    have hx := (f.label x).isLt
    have hy := (f.label y).isLt
    have hc := f.cut_le
    change ((bandReverseEquiv n f.cut f.cut_le (f.label x)).val < f.cut ∧
        f.cut ≤ (bandReverseEquiv n f.cut f.cut_le (f.label y)).val) ∨
      ((bandReverseEquiv n f.cut f.cut_le (f.label y)).val < f.cut ∧
        f.cut ≤ (bandReverseEquiv n f.cut f.cut_le (f.label x)).val)
    simp only [bandReverseEquiv_val]
    rcases f.cross h with hxy | hyx
    · left
      split_ifs <;> omega
    · right
      split_ifs <;> omega

@[simp] theorem invertBands_label (f : AlphaLabeling G n) (x : V) :
    (f.invertBands.label x).val = if (f.label x).val < f.cut
      then f.cut - 1 - (f.label x).val else f.cut + n - (f.label x).val := rfl

@[simp] theorem invertBands_cut (f : AlphaLabeling G n) : f.invertBands.cut = f.cut := rfl

end AlphaLabeling

end ExactPath
