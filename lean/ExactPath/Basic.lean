import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! Exact graph-level graceful and alpha labelings.
Both vertex ranks and edge lengths are bijections, so no edge multiplicity or
coverage hypothesis is hidden in a set-image equality. -/

namespace ExactPath

universe u v

/-- The absolute difference of the labels at an unordered edge. -/
def edgeLength {V : Type u} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => Nat.dist (f x) (f y), fun _ _ => Nat.dist_comm _ _⟩

@[simp] theorem edgeLength_mk {V : Type u} (f : V → ℕ) (x y : V) :
    edgeLength f s(x, y) = Nat.dist (f x) (f y) := rfl

/-- A graceful labeling of a graph with exactly n edges and n+1 vertices. -/
structure GracefulLabeling {V : Type u} (G : SimpleGraph V) (n : ℕ) where
  label : V ≃ Fin (n + 1)
  colors : G.edgeSet ≃ Fin n
  edge_length : ∀ e : G.edgeSet,
    edgeLength (fun x => (label x).val) e.val = (colors e).val + 1

/-- Ordinary graph gracefulness, without any supplied vertex numbering. -/
def Graceful {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ n, Nonempty (GracefulLabeling G n)

/-- An alpha labeling includes its literal separating cut. -/
structure AlphaLabeling {V : Type u} (G : SimpleGraph V) (n : ℕ)
    extends GracefulLabeling G n where
  cut : ℕ
  cut_le : cut ≤ n + 1
  cross : ∀ ⦃x y⦄, G.Adj x y →
    ((label x).val < cut ∧ cut ≤ (label y).val) ∨
    ((label y).val < cut ∧ cut ≤ (label x).val)

/-- Existence of an alpha labeling. -/
def Alpha {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ n, Nonempty (AlphaLabeling G n)

theorem Alpha.graceful {V : Type u} {G : SimpleGraph V} (h : Alpha G) :
    Graceful G := by
  obtain ⟨n, ⟨f⟩⟩ := h
  exact ⟨n, ⟨f.toGracefulLabeling⟩⟩

namespace GracefulLabeling

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

theorem label_injective (f : GracefulLabeling G n) :
    Function.Injective (fun x => (f.label x).val) := by
  intro x y h
  exact f.label.injective (Fin.ext h)

theorem card_vertices [Fintype V] (f : GracefulLabeling G n) :
    Fintype.card V = n + 1 := by
  simpa using Fintype.card_congr f.label

theorem card_edges [Fintype G.edgeSet] (f : GracefulLabeling G n) :
    Fintype.card G.edgeSet = n := by
  simpa using Fintype.card_congr f.colors

theorem unique_edge_length (f : GracefulLabeling G n) {d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∃! e : G.edgeSet, edgeLength (fun x => (f.label x).val) e.val = d := by
  let q : Fin n := ⟨d - 1, by omega⟩
  refine ⟨f.colors.symm q, ?_, ?_⟩
  · change edgeLength (fun x => (f.label x).val) (f.colors.symm q).val = d
    rw [f.edge_length]
    simp only [Equiv.apply_symm_apply]
    dsimp [q]
    omega
  · intro e he
    apply f.colors.injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply]
    have := f.edge_length e
    dsimp [q]
    omega

end GracefulLabeling

end ExactPath

