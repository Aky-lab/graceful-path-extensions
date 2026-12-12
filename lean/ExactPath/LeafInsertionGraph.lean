import ExactPath.LeafInsertionBounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace ExactPath.LeafInsertion

def graph (n : Nat) (es : Order) : SimpleGraph (Fin n) where
  Adj a b := Adj es a.val b.val
  symm := fun _ _ h => h.symm
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_bounds {n : Nat} {es : Order} (h : Bounded n es)
    {a b : Nat} (ha : Adj es a b) : a < n ∧ b < n := by
  rcases ha.2 with he | he
  · exact h _ he
  · exact (h _ he).symm

theorem Walk.graph_reachable {n : Nat} {es : Order} (he : Bounded n es)
    {a b : Nat} (w : Walk es a b) (ha : a < n) (hb : b < n) :
    (graph n es).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  revert ha hb
  induction w with
  | refl => intro ha hb; exact .refl _
  | @step a b c hab _ ih =>
    intro ha hc
    have hb := (adj_bounds he hab).2
    exact (SimpleGraph.Adj.reachable (G := graph n es)
      (u := ⟨a,ha⟩) (v := ⟨b,hb⟩) hab).trans (ih hb hc)

theorem LeafHistory.graph_connected {n es} (h : LeafHistory n es) :
    (graph n es).Connected := by
  have hn : 0 < n := by have := h.edge_count; omega
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ⟨fun a b => (h.connected a.val a.isLt b.val b.isLt).graph_reachable h.bounded _ _⟩

def Oriented (es : Order) : Prop := ∀ e, e ∈ es → e.1 < e.2

theorem LeafHistory.oriented {n es} (h : LeafHistory n es) : Oriented es := by
  induction h with
  | singleton => intro e he; cases he
  | @step n es hole parent _ _ _ hn ih =>
    intro e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      dsimp [orient]
      omega
    · obtain ⟨old, ho, rfl⟩ := List.mem_map.mp he
      exact (shift_lt_iff hole old.1 old.2).mpr (ih old ho)

def edgeAt {n : Nat} {es : Order} (hb : Bounded n es) (ho : Oriented es)
    (i : Fin es.length) : (graph n es).edgeSet :=
  ⟨s(⟨(es.get i).1,(hb _ (List.get_mem es i)).1⟩,
      ⟨(es.get i).2,(hb _ (List.get_mem es i)).2⟩),
    ⟨Nat.ne_of_lt (ho _ (List.get_mem es i)), Or.inl (List.get_mem es i)⟩⟩

theorem edgeAt_surjective {n : Nat} {es : Order} (hb : Bounded n es) (ho : Oriented es) :
    Function.Surjective (edgeAt hb ho) := by
  intro e
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha : Adj es a.val b.val := he
    rcases ha.2 with hm | hm
    · obtain ⟨i,hi⟩ := List.get_of_mem hm
      refine ⟨i, Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      left
      exact ⟨Fin.ext (congrArg Prod.fst hi), Fin.ext (congrArg Prod.snd hi)⟩
    · obtain ⟨i,hi⟩ := List.get_of_mem hm
      refine ⟨i, Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      right
      exact ⟨Fin.ext (congrArg Prod.fst hi), Fin.ext (congrArg Prod.snd hi)⟩

/-- Every valid literal leaf-insertion history constructs an actual tree.
This is universal in the number of vertices and does not assume gracefulness. -/
theorem LeafHistory.graph_isTree {n es} (h : LeafHistory n es) :
    (graph n es).IsTree := by
  have hc := h.graph_connected
  have hle := Nat.card_le_card_of_surjective (edgeAt h.bounded h.oriented)
    (edgeAt_surjective h.bounded h.oriented)
  have hlo := hc.card_vert_le_card_edgeSet_add_one
  have hn := h.edge_count
  simp only [Nat.card_fin] at hle hlo
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  exact ⟨hc, by simpa only [Nat.card_fin] using (show Nat.card (graph n es).edgeSet + 1 = n by omega)⟩

#print axioms LeafHistory.graph_connected
#print axioms LeafHistory.graph_isTree
end ExactPath.LeafInsertion
