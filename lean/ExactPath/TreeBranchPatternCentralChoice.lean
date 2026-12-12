import ExactPath.TreeBranchPatternSubdivisionLeaves
import ExactPath.TreeBranchPatternEvenTriple

/-! # Root the six-edge degree-three/four pattern at its actual junction edge -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
open OrderedBranchPacketData PacketContraction

variable {V : Type} {G : SimpleGraph V} {a b : V}

 theorem rooted_parent_none_iff (R : RootedEdgeEncoding G a)
    (length : {v : V // v≠a} → ℕ) (positive : ∀ e,0<length e) (e : {v : V // v≠a}) :
    (ofRooted R length positive).parent e=none ↔ R.parent e.val=a := by
  classical
  simp [ofRooted]

 theorem rooted_parent_some_iff (R : RootedEdgeEncoding G a)
    (length : {v : V // v≠a} → ℕ) (positive : ∀ e,0<length e)
    (e f : {v : V // v≠a}) :
    (ofRooted R length positive).parent e=some f ↔ R.parent e.val=f.val := by
  classical
  simp only [ofRooted]
  split_ifs with h
  · constructor
    · intro hh; cases hh
    · intro he; exact (f.property (he.symm.trans h)).elim
  · simp only [Option.some.injEq,Subtype.ext_iff]

 theorem rooted_leaf_no_children (R : RootedEdgeEncoding G a)
    (length : {v : V // v≠a} → ℕ) (positive : ∀ e,0<length e)
    (e : {v : V // v≠a}) (he : IsLeaf G e.val) :
    ∀ f,(ofRooted R length positive).parent f≠some e := by
  have hh := (orderedBranchOriginalEmbedding_isLeaf R length positive e.val).mpr he
  rw [orderedBranchOriginalEmbedding_child] at hh
  exact ((ofRooted R length positive).tip_leaf_iff_no_children
    (orderedBranch_parent_asymmetric R length positive) e).mp hh

/-- Once the actual junction edge is central, every remaining group is one
outer arm attached directly to one of its two endpoints. -/
theorem rooted_two_junction_parent_shape (R : RootedEdgeEncoding G a)
    (hab : G.Adj a b) (length : {v : V // v≠a} → ℕ) (positive : ∀ e,0<length e)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) (e : {v : V // v≠a}) :
    (ofRooted R length positive).parent e=none ∨
      (ofRooted R length positive).parent e=some ⟨b,hab.ne.symm⟩ := by
  cases hp : (ofRooted R length positive).parent e with
  | none => exact Or.inl rfl
  | some f =>
    right
    have hf : f=⟨b,hab.ne.symm⟩ := by
      by_contra h
      have hfb : f.val≠b := fun h'=>h (Subtype.ext h')
      exact rooted_leaf_no_children R length positive f (hleaf f.val f.property hfb) e hp
    simp only [hf]

/-- Noncentral groups are leaves in the source parent relation. -/
theorem rooted_two_junction_no_children (R : RootedEdgeEncoding G a)
    (hab : G.Adj a b) (length : {v : V // v≠a} → ℕ) (positive : ∀ e,0<length e)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) (e : {v : V // v≠a})
    (he : e≠⟨b,hab.ne.symm⟩) :
    ∀ f,(ofRooted R length positive).parent f≠some e :=
  rooted_leaf_no_children R length positive e
    (hleaf e.val e.property (fun h=>he (Subtype.ext h)))

/-- Actual outer neighbors at either endpoint of the selected central edge. -/
abbrev OuterNeighbor (G : SimpleGraph V) (a b : V) (hab : G.Adj a b) :=
  {v : G.neighborSet a // v≠⟨b,hab⟩}

 theorem outerNeighbor_card [Fintype V] [DecidableRel G.Adj]
    (hab : G.Adj a b) : Fintype.card (OuterNeighbor G a b hab)+1=G.degree a := by
  classical
  have hh := Fintype.card_subtype_compl (fun v : G.neighborSet a=>v=⟨b,hab⟩)
  have hc := Fintype.card_pos_iff.mpr (show Nonempty (G.neighborSet a) from ⟨⟨b,hab⟩⟩)
  simp only [Fintype.card_subtype_eq] at hh
  change Fintype.card (OuterNeighbor G a b hab)=Fintype.card (G.neighborSet a)-1 at hh
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  omega

/-- Original parent names attached to the root, apart from the central group. -/
abbrev LeftOuter (R : RootedEdgeEncoding G a) (hab : G.Adj a b) :=
  {e : {v : V // v≠a} // e≠⟨b,hab.ne.symm⟩ ∧ R.parent e.val=a}

/-- Original parent names attached to the other junction. -/
abbrev RightOuter (R : RootedEdgeEncoding G a) (hab : G.Adj a b) :=
  {e : {v : V // v≠a} // R.parent e.val=b}

noncomputable def leftOuterNeighborEquiv (R : RootedEdgeEncoding G a) (hab : G.Adj a b) :
    LeftOuter R hab ≃ OuterNeighbor G a b hab where
  toFun e := ⟨⟨e.val.val,(R.adj_iff a e.val.val).mpr (Or.inr ⟨e.val.property,e.property.2⟩)⟩,
    fun h=>e.property.1 (Subtype.ext (congrArg (fun x : G.neighborSet a=>x.val) h))⟩
  invFun v := ⟨⟨v.val.val,v.val.property.ne.symm⟩,⟨
    fun h=>v.property (Subtype.ext (congrArg (fun e : {v : V // v≠a}=>e.val) h)),by
      rcases (R.adj_iff a v.val.val).mp v.val.property with h|h
      · exact (h.1 rfl).elim
      · exact h.2⟩⟩
  left_inv := by intro e; rfl
  right_inv := by intro v; rfl

noncomputable def rightOuterNeighborEquiv (R : RootedEdgeEncoding G a) (hab : G.Adj a b) :
    RightOuter R hab ≃ OuterNeighbor G b a hab.symm := by
  have hpb : R.parent b=a := by
    rcases (R.adj_iff a b).mp hab with h|h
    · exact (h.1 rfl).elim
    · exact h.2
  refine {
    toFun := fun e=>⟨⟨e.val.val,(R.adj_iff b e.val.val).mpr (Or.inr ⟨e.val.property,e.property⟩)⟩,
      fun h=>e.val.property (congrArg (fun x : G.neighborSet b=>x.val) h)⟩
    invFun := fun v=>⟨⟨v.val.val,fun h=>v.property (Subtype.ext h)⟩,?_⟩
    left_inv := by intro e; rfl
    right_inv := by intro v; rfl }
  rcases (R.adj_iff b v.val.val).mp v.val.property with h|h
  · have hv : v.val.val=a := h.2.symm.trans hpb
    exact (v.property (Subtype.ext hv)).elim
  · exact h.2

 theorem leftOuter_card [Fintype V] [DecidableRel G.Adj] (R : RootedEdgeEncoding G a)
    (hab : G.Adj a b) (ha : G.degree a=3) : Fintype.card (LeftOuter R hab)=2 := by
  classical
  have hh := Fintype.card_congr (leftOuterNeighborEquiv R hab)
  have hc := outerNeighbor_card hab
  omega

 theorem rightOuter_card [Fintype V] [DecidableRel G.Adj] (R : RootedEdgeEncoding G a)
    (hab : G.Adj a b) (hb : G.degree b=4) : Fintype.card (RightOuter R hab)=3 := by
  classical
  have hh := Fintype.card_congr (rightOuterNeighborEquiv R hab)
  have hc := outerNeighbor_card hab.symm
  omega

end ExactPath.TreeBranchPattern
