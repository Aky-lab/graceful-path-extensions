import ExactPath.EulerLineCriterionGraph
import Mathlib.Logic.Equiv.Fin.Basic

namespace ExactPath.StarPairArm
universe u

/-- A star retaining the names of its leaves. `none` is its center. -/
def star (L : Type u) : SimpleGraph (Option L) where
  Adj x y := (x = none ∧ y ≠ none) ∨ (y = none ∧ x ≠ none)
  symm := by tauto
  loopless := ⟨by intro x; simp⟩

@[simp] theorem star_adj {L : Type u} (x y : Option L) :
    (star L).Adj x y ↔ (x = none ∧ y ≠ none) ∨ (y = none ∧ x ≠ none) := Iff.rfl

def leafEdge {L : Type u} (x : L) : (star L).edgeSet :=
  ⟨s(none, some x), by simp⟩

noncomputable def edgeEquiv (L : Type u) : L ≃ (star L).edgeSet :=
  Equiv.ofBijective leafEdge (by
    constructor
    · intro x y h
      have hh := congrArg Subtype.val h
      simpa [leafEdge, Sym2.eq_iff] using hh
    · rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        change (star L).Adj x y at he
        cases x <;> cases y
        · simp at he
        · exact ⟨_, rfl⟩
        · exact ⟨_, Subtype.ext Sym2.eq_swap⟩
        · simp at he)

@[simp] theorem edgeEquiv_apply {L : Type u} (x : L) :
    edgeEquiv L x = leafEdge x := rfl

theorem star_tree (L : Type u) [Fintype L] : (star L).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · refine ⟨?_⟩
    have h : ∀ x : Option L, (star L).Reachable none x := by
      intro x
      cases x with
      | none => exact SimpleGraph.Reachable.refl _
      | some x => exact SimpleGraph.Adj.reachable (by simp)
    intro x y
    exact (h x).symm.trans (h y)
  · rw [Nat.card_congr (edgeEquiv L).symm]
    simp [Nat.card_eq_fintype_card]

/-- Every permutation of the leaves is a literal alpha labeling of the same star. -/
noncomputable def alpha {L : Type u} {m : ℕ} (e : L ≃ Fin m) :
    AlphaLabeling (star L) m where
  label := (Equiv.optionCongr e).trans (finSuccEquiv m).symm
  colors := (edgeEquiv L).symm.trans e
  edge_length := by
    intro z
    obtain ⟨x, rfl⟩ := (edgeEquiv L).surjective z
    change Nat.dist 0 ((e x).val + 1) = (e ((edgeEquiv L).symm (edgeEquiv L x))).val + 1
    rw [Equiv.symm_apply_apply]
    exact Nat.dist_zero_left _
  cut := 1
  cut_le := by omega
  cross := by
    intro x y h
    cases x <;> cases y <;> simp_all [finSuccEquiv]

@[simp] theorem alpha_center {L : Type u} {m : ℕ} (e : L ≃ Fin m) :
    ((alpha e).label none).val = 0 := rfl

@[simp] theorem alpha_leaf {L : Type u} {m : ℕ} (e : L ≃ Fin m) (x : L) :
    ((alpha e).label (some x)).val = (e x).val + 1 := rfl

noncomputable def core {L : Type u} [Fintype L] {m : ℕ} (e : L ≃ Fin m) :
    EvenInsertion.Core 1 (Option L) :=
  EvenInsertion.alphaCore (alpha e) (star_tree L)

@[simp] theorem core_bin {L : Type u} [Fintype L] {m : ℕ}
    (e : L ≃ Fin m) (x : L) :
    EulerState.bin 1 (core e).physical ((core e).rank (some x)) = 1 - (e x).val := by
  change (EvenInsertion.adjusted 1 (((alpha e).label (some x)).val) - (-1)) / 1 = _
  rw [alpha_leaf]
  simp only [EvenInsertion.adjusted]
  split_ifs <;> push_cast <;> omega

end ExactPath.StarPairArm
