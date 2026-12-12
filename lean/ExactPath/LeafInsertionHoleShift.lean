import Std

/-! Reconstructed from the published Python leaf-insertion procedure, not from
lost proof sources. This file proves the literal hole-shift embedding and its
induced undirected adjacency statement. No finite enumeration is assumed. -/
namespace ExactPath.LeafInsertion

abbrev Edge := Nat × Nat
abbrev Order := List Edge

/-- Make room for one new vertex at the specified rank. -/
def shift (hole rank : Nat) : Nat := if rank < hole then rank else rank + 1

def shiftEdge (hole : Nat) (e : Edge) : Edge := (shift hole e.1, shift hole e.2)
def shifted (hole : Nat) (es : Order) : Order := es.map (shiftEdge hole)
def orient (a b : Nat) : Edge := (min a b, max a b)
/-- Literal insertion before the irrelevant final edge-list sort. -/
def insert (es : Order) (hole parent : Nat) : Order :=
  orient hole parent :: shifted hole es

/-- Undirected edge-list adjacency, with loops excluded explicitly. -/
def Adj (es : Order) (a b : Nat) : Prop :=
  a ≠ b ∧ ((a,b) ∈ es ∨ (b,a) ∈ es)

/-- The adjacency semantics ignores edge-list order, including the final sort. -/
theorem adj_of_mem_iff {es fs : Order}
    (h : ∀ e, e ∈ es ↔ e ∈ fs) (a b : Nat) : Adj es a b ↔ Adj fs a b := by
  simp only [Adj, h]

theorem shift_ne_hole (hole rank : Nat) : shift hole rank ≠ hole := by
  unfold shift
  split <;> omega

theorem shift_injective {hole a b : Nat} (h : shift hole a = shift hole b) : a = b := by
  unfold shift at h
  split at h <;> split at h <;> omega

theorem shift_lt_iff (hole a b : Nat) : shift hole a < shift hole b ↔ a < b := by
  unfold shift
  split <;> split <;> omega

theorem shift_bound {n hole rank : Nat} (h : rank < n) : shift hole rank < n + 1 := by
  unfold shift
  split <;> omega

theorem shift_image {n hole rank : Nat} (hh : hole ≤ n) :
    (∃ old, old < n ∧ shift hole old = rank) ↔ rank < n + 1 ∧ rank ≠ hole := by
  constructor
  · rintro ⟨old, ho, rfl⟩
    exact ⟨shift_bound ho, shift_ne_hole _ _⟩
  · rintro ⟨hr, hn⟩
    by_cases h : rank < hole
    · exact ⟨rank, by omega, by simp [shift, h]⟩
    · refine ⟨rank - 1, by omega, ?_⟩
      have h' : ¬ rank - 1 < hole := by omega
      simp only [shift, if_neg h']
      omega

theorem shift_length {hole a b : Nat} (hab : a ≤ b) :
    shift hole b - shift hole a = (b - a) + if a < hole ∧ hole ≤ b then 1 else 0 := by
  unfold shift
  split <;> split <;> split <;> omega

theorem mem_shifted_pair (es : Order) (hole a b : Nat) :
    (shift hole a, shift hole b) ∈ shifted hole es ↔ (a,b) ∈ es := by
  simp only [shifted, List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩, hm, he⟩
    have ha : x = a := shift_injective (congrArg Prod.fst he)
    have hb : y = b := shift_injective (congrArg Prod.snd he)
    simpa only [ha, hb] using hm
  · intro hm
    exact ⟨(a,b), hm, rfl⟩

theorem orient_pair (hole parent a b : Nat) :
    ((a,b) = orient hole parent ∨ (b,a) = orient hole parent) ↔
      ((a = hole ∧ b = parent) ∨ (a = parent ∧ b = hole)) := by
  simp only [orient, Prod.mk.injEq]
  omega

theorem insert_adj (es : Order) (hole parent a b : Nat) :
    Adj (insert es hole parent) a b ↔
      a ≠ b ∧ (((a = hole ∧ b = parent) ∨ (a = parent ∧ b = hole)) ∨
        ((a,b) ∈ shifted hole es ∨ (b,a) ∈ shifted hole es)) := by
  simp only [Adj, insert, List.mem_cons]
  constructor
  · rintro ⟨hne, (he | hm) | (he | hm)⟩
    · exact ⟨hne, Or.inl ((orient_pair hole parent a b).mp (Or.inl he))⟩
    · exact ⟨hne, Or.inr (Or.inl hm)⟩
    · exact ⟨hne, Or.inl ((orient_pair hole parent a b).mp (Or.inr he))⟩
    · exact ⟨hne, Or.inr (Or.inr hm)⟩
  · rintro ⟨hne, he | hm⟩
    · rcases (orient_pair hole parent a b).mpr he with he | he
      · exact ⟨hne, Or.inl (Or.inl he)⟩
      · exact ⟨hne, Or.inr (Or.inl he)⟩
    · rcases hm with hm | hm
      · exact ⟨hne, Or.inl (Or.inr hm)⟩
      · exact ⟨hne, Or.inr (Or.inr hm)⟩

/-- The old graph is the induced graph on all ranks except the new hole. -/
theorem insert_old_adj (es : Order) (hole parent a b : Nat) :
    Adj (insert es hole parent) (shift hole a) (shift hole b) ↔ Adj es a b := by
  rw [insert_adj, mem_shifted_pair, mem_shifted_pair]
  have ha := shift_ne_hole hole a
  have hb := shift_ne_hole hole b
  have hi : shift hole a ≠ shift hole b ↔ a ≠ b := by
    constructor
    · intro h e; exact h (congrArg (shift hole) e)
    · intro h e; exact h (shift_injective e)
  simp only [ha, hb, false_and, and_false, or_self, false_or, hi, Adj]

theorem shifted_no_hole_left (es : Order) (hole b : Nat) :
    (hole,b) ∉ shifted hole es := by
  intro hm
  obtain ⟨e, _, he⟩ := List.mem_map.mp hm
  exact shift_ne_hole hole e.1 (congrArg Prod.fst he)

theorem shifted_no_hole_right (es : Order) (hole a : Nat) :
    (a,hole) ∉ shifted hole es := by
  intro hm
  obtain ⟨e, _, he⟩ := List.mem_map.mp hm
  exact shift_ne_hole hole e.2 (congrArg Prod.snd he)

/-- The newly inserted vertex has exactly its declared parent as neighbor. -/
theorem insert_hole_adj (es : Order) (hole parent b : Nat) (hp : parent ≠ hole) :
    Adj (insert es hole parent) hole b ↔ b = parent := by
  rw [insert_adj]
  have hl := shifted_no_hole_left es hole b
  have hr := shifted_no_hole_right es hole b
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases h with h | h
      · exact h.2
      · exact False.elim (hne h.2.symm)
    · exact False.elim (h.elim hl hr)
  · intro h
    subst b
    exact ⟨Ne.symm hp, Or.inl (Or.inl ⟨rfl,rfl⟩)⟩

#print axioms shift_image
#print axioms shift_length
#print axioms insert_old_adj
#print axioms insert_hole_adj
end ExactPath.LeafInsertion
