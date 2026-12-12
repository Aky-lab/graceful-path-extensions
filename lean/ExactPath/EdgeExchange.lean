import ExactPath.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Logic.Equiv.Set

/-! A literal one-edge exchange, retaining vertex labels and matching the
removed edge to its replacement. -/
namespace ExactPath

universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Delete one named edge and insert one named non-loop edge. -/
def exchangeEdge (G : SimpleGraph V) (old : Sym2 V) (a b : V) : SimpleGraph V :=
  G.deleteEdges {old} ⊔ SimpleGraph.edge a b

@[simp] theorem exchangeEdge_mem (old : Sym2 V) (a b : V) (hab : a ≠ b)
    (e : Sym2 V) :
    e ∈ (exchangeEdge G old a b).edgeSet ↔
      (e ∈ G.edgeSet ∧ e ≠ old) ∨ e = s(a,b) := by
  simp only [exchangeEdge, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
    SimpleGraph.edgeSet_edge, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by simpa only [Sym2.mk_isDiag_iff] using hab⟩

/-- The edge-set equivalence literally swaps the two named unordered pairs. -/
noncomputable def exchangeEdgeEquiv (old : G.edgeSet) (a b : V)
    (hab : a ≠ b) (hnew : ¬ G.Adj a b) :
    G.edgeSet ≃ (exchangeEdge G old.val a b).edgeSet := by
  classical
  let swap := Equiv.swap old.val s(a,b)
  have hnot : s(a,b) ∉ G.edgeSet := hnew
  have hne : old.val ≠ s(a,b) := by
    intro h; exact hnot (h ▸ old.property)
  refine {
    toFun := fun e => ⟨swap e.val, ?_⟩
    invFun := fun e => ⟨swap e.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [exchangeEdge_mem _ _ _ hab]
    by_cases he : e.val = old.val
    · right; simp [swap, he]
    · left
      have hen : e.val ≠ s(a,b) := by intro h; exact hnot (h ▸ e.property)
      simpa [swap, Equiv.swap_apply_of_ne_of_ne he hen] using And.intro e.property he
  · have he := (exchangeEdge_mem old.val a b hab e.val).mp e.property
    rcases he with ⟨he, hneq⟩ | he
    · have hen : e.val ≠ s(a,b) := by intro h; exact hnot (h ▸ he)
      simpa [swap, Equiv.swap_apply_of_ne_of_ne hneq hen] using he
    · simp [swap, he]
  · intro e; apply Subtype.ext; exact Equiv.swap_apply_self _ _ _
  · intro e; apply Subtype.ext; exact Equiv.swap_apply_self _ _ _

open scoped Classical in
@[simp] theorem exchangeEdgeEquiv_val (old : G.edgeSet) (a b : V)
    (hab : a ≠ b) (hnew : ¬ G.Adj a b) (e : G.edgeSet) :
    (exchangeEdgeEquiv old a b hab hnew e).val = Equiv.swap old.val s(a,b) e.val := rfl

/-- Any equal-length edge exchange preserves all graceful edge identities. -/
noncomputable def GracefulLabeling.exchange (f : GracefulLabeling G n)
    (old : G.edgeSet) (a b : V) (hab : a ≠ b) (hnew : ¬ G.Adj a b)
    (hlen : edgeLength (fun x => (f.label x).val) s(a,b) =
      edgeLength (fun x => (f.label x).val) old.val) :
    GracefulLabeling (exchangeEdge G old.val a b) n where
  label := f.label
  colors := (exchangeEdgeEquiv old a b hab hnew).symm.trans f.colors
  edge_length e := by
    classical
    obtain ⟨e, rfl⟩ := (exchangeEdgeEquiv old a b hab hnew).surjective e
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [exchangeEdgeEquiv_val]
    by_cases he : e.val = old.val
    · rw [he, Equiv.swap_apply_left, hlen]
      have heq : e = old := Subtype.ext he
      simpa [heq] using f.edge_length old
    · have hen : e.val ≠ s(a,b) := by
        intro h
        have hadj : s(a,b) ∈ G.edgeSet := h ▸ e.property
        exact hnew hadj
      rw [Equiv.swap_apply_of_ne_of_ne he hen]
      exact f.edge_length e

/-- A replacement crossing the existing cut also preserves alpha separation. -/
noncomputable def AlphaLabeling.exchange (f : AlphaLabeling G n)
    (old : G.edgeSet) (a b : V) (hab : a ≠ b) (hnew : ¬ G.Adj a b)
    (hlen : edgeLength (fun x => (f.label x).val) s(a,b) =
      edgeLength (fun x => (f.label x).val) old.val)
    (hcross : ((f.label a).val < f.cut ∧ f.cut ≤ (f.label b).val) ∨
      ((f.label b).val < f.cut ∧ f.cut ≤ (f.label a).val)) :
    AlphaLabeling (exchangeEdge G old.val a b) n where
  toGracefulLabeling := f.toGracefulLabeling.exchange old a b hab hnew hlen
  cut := f.cut
  cut_le := f.cut_le
  cross x y h := by
    change ((f.label x).val < f.cut ∧ f.cut ≤ (f.label y).val) ∨
      ((f.label y).val < f.cut ∧ f.cut ≤ (f.label x).val)
    have he := (exchangeEdge_mem old.val a b hab s(x,y)).mp h
    rcases he with h | he
    · exact f.cross h.1
    · rcases Sym2.eq_iff.mp he with he | he
      · rcases he with ⟨rfl, rfl⟩; exact hcross
      · rcases he with ⟨rfl, rfl⟩; exact hcross.symm

/-- On a finite tree, an equal-cardinality edge exchange is a tree whenever
its new graph is connected. This statement does not use a labeling. -/
theorem exchangeEdge_isTree_of_connected [Finite V] (old : G.edgeSet) (a b : V)
    (hab : a ≠ b) (hnew : ¬ G.Adj a b) (hG : G.IsTree)
    (hconn : (exchangeEdge G old.val a b).Connected) :
    (exchangeEdge G old.val a b).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  have he := Nat.card_congr (exchangeEdgeEquiv old a b hab hnew)
  omega

end ExactPath
