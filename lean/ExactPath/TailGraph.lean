import ExactPath.BlockJoinGraph
import ExactPath.PathOrdersGraph

/-! A literal pendant path, including the zero-length case. -/
namespace ExactPath

universe u
variable {V : Type u}

/-- Add `l` new vertices in a path at `r`, with tail position zero next to `r`. -/
def pendantGraph (G : SimpleGraph V) (r : V) (l : ℕ) : SimpleGraph (V ⊕ Fin l) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr j => a=r ∧ j.val=0
    | .inr i, .inl b => b=r ∧ i.val=0
    | .inr i, .inr j => (SimpleGraph.pathGraph l).Adj i j
  symm := by intro a b; cases a <;> cases b <;> simp_all [SimpleGraph.adj_comm]
  loopless := ⟨by intro a; cases a <;> simp⟩

@[simp] theorem pendantGraph_adj_inl (G : SimpleGraph V) (r : V) (l : ℕ) (a b : V) :
    (pendantGraph G r l).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl

@[simp] theorem pendantGraph_adj_cross (G : SimpleGraph V) (r : V) (l : ℕ)
    (a : V) (j : Fin l) :
    (pendantGraph G r l).Adj (.inl a) (.inr j) ↔ a=r ∧ j.val=0 := Iff.rfl

@[simp] theorem pendantGraph_adj_cross_rev (G : SimpleGraph V) (r : V) (l : ℕ)
    (i : Fin l) (b : V) :
    (pendantGraph G r l).Adj (.inr i) (.inl b) ↔ b=r ∧ i.val=0 := Iff.rfl

@[simp] theorem pendantGraph_adj_inr (G : SimpleGraph V) (r : V) (l : ℕ)
    (i j : Fin l) :
    (pendantGraph G r l).Adj (.inr i) (.inr j) ↔
      (SimpleGraph.pathGraph l).Adj i j := Iff.rfl

/-- The far endpoint of a nonempty added path. -/
def pendantTip (l : ℕ) (hl : 0<l) : V ⊕ Fin l := .inr (pathLast hl)

/-- For a positive length this is exactly a single bridge to the path graph. -/
theorem pendantGraph_eq_bridge (G : SimpleGraph V) (r : V) (l : ℕ) (hl : 0<l) :
    pendantGraph G r l = bridgeGraph G (SimpleGraph.pathGraph l) r (pathFirst hl) := by
  ext a b
  cases a <;> cases b <;> simp [pendantGraph, pathFirst, Fin.ext_iff]

/-- Adding no vertices changes no graph. -/
def pendantZeroIso (G : SimpleGraph V) (r : V) : pendantGraph G r 0 ≃g G where
  toEquiv := Equiv.sumEmpty V (Fin 0)
  map_rel_iff' := by
    intro a b
    cases a with
    | inl a => cases b with
      | inl b => rfl
      | inr b => exact Fin.elim0 b
    | inr a => exact Fin.elim0 a

/-- A pendant path preserves being an actual tree. -/
theorem pendantGraph_isTree (G : SimpleGraph V) (r : V) (l : ℕ) (hG : G.IsTree) :
    (pendantGraph G r l).IsTree := by
  cases l with
  | zero => exact (pendantZeroIso G r).isTree_iff.mpr hG
  | succ l =>
    rw [pendantGraph_eq_bridge G r (l+1) (by omega)]
    exact bridgeGraph_isTree G _ r _ hG (pathGraph_isTree (l+1) (by omega))

end ExactPath
