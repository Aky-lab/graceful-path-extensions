import ExactPath.PathOrdersGraph
import ExactPath.RootedEdgeEncoding

namespace ExactPath

/-- A root and named oriented edges. A packet contains every vertex of an
edge path except its proximal endpoint; its last vertex is the original child.
This data has no labeling or graph-isomorphism fields. -/
structure OrderedBranchPacketData where
  E : Type
  length : E → ℕ
  positive : ∀ e, 0 < length e
  parent : E → Option E
  parent_ne : ∀ e, parent e ≠ some e

namespace OrderedBranchPacketData

abbrev Vertex (D : OrderedBranchPacketData) := Option (Σ e : D.E, Fin (D.length e))

def tip (D : OrderedBranchPacketData) : Option D.E → D.Vertex
  | none => none
  | some e => some ⟨e, pathLast (D.positive e)⟩

/-- Independent simultaneous subdivision adjacency: consecutive vertices
on an edge path, or its first vertex joined to the parent's original endpoint. -/
def graph (D : OrderedBranchPacketData) : SimpleGraph D.Vertex where
  Adj
    | none, none => False
    | none, some ⟨e,i⟩ => D.parent e = none ∧ i.val=0
    | some ⟨e,i⟩, none => D.parent e = none ∧ i.val=0
    | some ⟨e,i⟩, some ⟨f,j⟩ =>
      (e=f ∧ (i.val+1=j.val ∨ j.val+1=i.val)) ∨
      (D.parent f=some e ∧ i.val+1=D.length e ∧ j.val=0) ∨
      (D.parent e=some f ∧ j.val+1=D.length f ∧ i.val=0)
  symm := by
    intro x y h
    cases x with
    | none => cases y <;> exact h
    | some x => cases y with
      | none => exact h
      | some y =>
        rcases x with ⟨e,i⟩
        rcases y with ⟨f,j⟩
        rcases h with ⟨hef, hij⟩ | h | h
        · exact Or.inl ⟨hef.symm, hij.symm⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
  loopless := ⟨by
    intro x
    cases x with
    | none => simp
    | some x =>
      rcases x with ⟨e,i⟩
      simp [D.parent_ne]
    ⟩

/-- The core's original named vertices are the root and one distal endpoint
per edge, with all internal path vertices remaining separate. -/
def originalVertex (D : OrderedBranchPacketData) : Option D.E ↪ D.Vertex where
  toFun := D.tip
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all [tip]

/-- Build simultaneous subdivision data directly from an actual rooted tree's
extracted edge orientation. Each nonroot vertex names its incoming edge. -/
noncomputable def ofRooted {V : Type} {G : SimpleGraph V} {r : V}
    (R : RootedEdgeEncoding G r) (length : {v : V // v≠r} → ℕ)
    (positive : ∀ e, 0<length e) : OrderedBranchPacketData where
  E := {v : V // v≠r}
  length := length
  positive := positive
  parent e := by
    classical
    exact if h : R.parent e.val = r then none else some ⟨R.parent e.val,h⟩
  parent_ne e := by
    classical
    split_ifs with h
    · simp
    · intro he
      have hv := congrArg (fun x : Option {v : V // v≠r} => x.map Subtype.val) he
      simp only [Option.map_some, Option.some.injEq] at hv
      exact R.parent_ne e.property hv

/-- Add a named leaf edge with its prescribed positive physical length. -/
def attach (D : OrderedBranchPacketData) (p : Option D.E) (n : ℕ) (hn : 0<n) :
    OrderedBranchPacketData where
  E := D.E ⊕ Fin 1
  length := Sum.elim D.length (fun _ => n)
  positive e := by cases e with
    | inl e => exact D.positive e
    | inr _ => exact hn
  parent := Sum.elim (fun e => (D.parent e).map Sum.inl) (fun _ => p.map Sum.inl)
  parent_ne e := by
    cases e with
    | inl e =>
      intro h
      have hh : (D.parent e).map Sum.inl = some (Sum.inl e) := h
      cases hp : D.parent e <;> simp_all [D.parent_ne]
    | inr e => cases p <;> simp

def attachVertex (D : OrderedBranchPacketData) (p : Option D.E) (n : ℕ) (hn : 0<n) :
    D.Vertex ⊕ Fin n ≃ (D.attach p n hn).Vertex where
  toFun
    | .inl none => none
    | .inl (some ⟨e,i⟩) => some ⟨.inl e,i⟩
    | .inr i => some ⟨.inr 0,i⟩
  invFun
    | none => .inl none
    | some ⟨.inl e,i⟩ => .inl (some ⟨e,i⟩)
    | some ⟨.inr _,i⟩ => .inr i
  left_inv := by
    intro x
    cases x with
    | inl x => cases x <;> rfl
    | inr i => rfl
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some x =>
      rcases x with ⟨e,i⟩
      cases e with
      | inl e => rfl
      | inr e => have he : e=0 := Subsingleton.elim _ _; subst e; rfl

theorem attach_adj_old (D : OrderedBranchPacketData) (p : Option D.E)
    (n : ℕ) (hn : 0<n) (x y : D.Vertex) :
    (D.attach p n hn).graph.Adj (D.attachVertex p n hn (.inl x))
      (D.attachVertex p n hn (.inl y)) ↔ D.graph.Adj x y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some y => rcases y with ⟨e,i⟩; simp [graph, attachVertex, attach]
  | some x =>
    rcases x with ⟨e,i⟩
    cases y with
    | none => simp [graph, attachVertex, attach]
    | some y =>
      rcases y with ⟨f,j⟩
      cases hp : D.parent e <;> cases hq : D.parent f <;>
        simp [graph, attachVertex, attach, hp, hq]

theorem attach_adj_cross (D : OrderedBranchPacketData) (p : Option D.E)
    (n : ℕ) (hn : 0<n) (x : D.Vertex) (j : Fin n) :
    (D.attach p n hn).graph.Adj (D.attachVertex p n hn (.inl x))
      (D.attachVertex p n hn (.inr j)) ↔ x=D.tip p ∧ j.val=0 := by
  cases x with
  | none => cases p <;> simp [graph, attachVertex, attach, tip]
  | some x =>
    rcases x with ⟨e,i⟩
    cases p with
    | none => cases hp : D.parent e <;> simp [graph, attachVertex, attach, tip, hp]
    | some f =>
      by_cases h : e=f
      · subst f
        cases hp : D.parent e <;>
          simp [graph, attachVertex, attach, tip, hp, pathLast, Fin.ext_iff]
        all_goals have := i.isLt; omega
      · cases hp : D.parent e <;>
          simp [graph, attachVertex, attach, tip, hp, h, Ne.symm h]

/-- The canonical simultaneous subdivision grows by exactly one path packet.
The isomorphism is constructed, not supplied by a caller. -/
def attachIso (D : OrderedBranchPacketData) (p : Option D.E)
    (n : ℕ) (hn : 0<n) :
    bridgeGraph D.graph (SimpleGraph.pathGraph n) (D.tip p) (pathFirst hn) ≃g
      (D.attach p n hn).graph where
  toEquiv := D.attachVertex p n hn
  map_rel_iff' := by
    intro x y
    change (D.attach p n hn).graph.Adj (D.attachVertex p n hn x)
      (D.attachVertex p n hn y) ↔ _
    cases x with
    | inl x => cases y with
      | inl y => simpa using D.attach_adj_old p n hn x y
      | inr y => simpa [pathFirst, Fin.ext_iff] using D.attach_adj_cross p n hn x y
    | inr x => cases y with
      | inl y =>
        rw [SimpleGraph.adj_comm, D.attach_adj_cross]
        simp [pathFirst, Fin.ext_iff]
      | inr y =>
        cases p <;> simp [graph, attachVertex, attach, SimpleGraph.pathGraph_adj]

end OrderedBranchPacketData

end ExactPath
