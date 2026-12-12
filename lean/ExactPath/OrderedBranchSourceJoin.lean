import ExactPath.OrderedBranchSourceLoads

namespace ExactPath

/-- Choose the direction relevant to the side currently being assembled. -/
def orderedBranchMeasure {a b : ℕ} (right : Bool) (v : Fin a ⊕ Fin b) : ℕ :=
  if right then classDeficit v else classIndex v

/-- Transport the complete class-index labeling, retaining edge identities. -/
def orderedBranchIndexPullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : ℕ} (i : G ≃g H) (f : AlphaIndexing H a b) : AlphaIndexing G a b where
  nonempty := f.nonempty
  vertex := i.toEquiv.trans f.vertex
  colors := i.mapEdgeSet.trans f.colors
  cross := by intro x y h; exact f.cross (i.map_rel_iff.mpr h)
  edge_sum := by
    intro e
    have hs := f.edge_sum (i.mapEdgeSet e)
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => exact hs

 theorem orderedBranch_joinSide {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (right : Bool) (f : AlphaIndexing G a a) (r : V) (hb : 0<b)
    (hfit : orderedBranchMeasure right (f.vertex r) < b) :
    ∃ F : AlphaIndexing
      (bridgeGraph G (SimpleGraph.pathGraph (2*b)) r (pathFirst (by omega))) (a+b) (a+b),
      (∀ x, orderedBranchMeasure right (F.vertex (.inl x)) =
        orderedBranchMeasure right (f.vertex x)+b) ∧
      orderedBranchMeasure right (F.vertex (.inr (pathLast (by omega)))) =
        orderedBranchMeasure right (f.vertex r) ∧
      (∀ x, orderedBranchMeasure (!right) (F.vertex (.inl x)) =
        orderedBranchMeasure (!right) (f.vertex x)) := by
  cases right with
  | false =>
    obtain ⟨F,hd,hi,ht⟩ := orderedBranch_prepend f r hb hfit
    exact ⟨F,hi,ht,hd⟩
  | true =>
    obtain ⟨F,hi,hd,ht⟩ := orderedBranch_append f r hb hfit
    exact ⟨F,hd,ht,hi⟩

namespace OrderedBranchPacketData

@[simp] theorem attachVertex_tip_old (D : OrderedBranchPacketData) (p q : Option D.E)
    (n : ℕ) (hn : 0<n) :
    D.attachVertex p n hn (.inl (D.tip q)) = (D.attach p n hn).tip (q.map Sum.inl) := by
  cases q <;> rfl

@[simp] theorem attachVertex_tip_new (D : OrderedBranchPacketData) (p : Option D.E)
    (n : ℕ) (hn : 0<n) :
    D.attachVertex p n hn (.inr (pathLast hn)) =
      (D.attach p n hn).tip (some (.inr 0)) := rfl

/-- The local append/prepend construction on independent simultaneous-source
adjacency, with all endpoint invariants needed by a source edge-order proof. -/
theorem joinSide (D : OrderedBranchPacketData) (right : Bool) {a b : ℕ}
    (f : AlphaIndexing D.graph a a) (p : Option D.E) (hb : 0<b)
    (hfit : orderedBranchMeasure right (f.vertex (D.tip p)) < b) :
    ∃ F : AlphaIndexing (D.attach p (2*b) (by omega)).graph (a+b) (a+b),
      (∀ q : Option D.E, orderedBranchMeasure right
        (F.vertex ((D.attach p (2*b) (by omega)).tip (q.map Sum.inl))) =
        orderedBranchMeasure right (f.vertex (D.tip q))+b) ∧
      orderedBranchMeasure right
        (F.vertex ((D.attach p (2*b) (by omega)).tip (some (.inr 0)))) =
        orderedBranchMeasure right (f.vertex (D.tip p)) ∧
      orderedBranchMeasure (!right) (F.vertex none) =
        orderedBranchMeasure (!right) (f.vertex none) := by
  obtain ⟨g,hold,hnew,hroot⟩ := orderedBranch_joinSide right f (D.tip p) hb hfit
  let i := D.attachIso p (2*b) (show 0<2*b by omega)
  let F := orderedBranchIndexPullback i.symm g
  have hv (x : D.Vertex ⊕ Fin (2*b)) : F.vertex (i x) = g.vertex x := by
    change g.vertex (i.symm (i x)) = _
    rw [i.symm_apply_apply]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro q
    have he : (D.attach p (2*b) (by omega)).tip (q.map Sum.inl) = i (.inl (D.tip q)) :=
      (D.attachVertex_tip_old p q _ _).symm
    rw [he,hv]
    exact hold _
  · have he : (D.attach p (2*b) (by omega)).tip (some (.inr 0)) =
        i (.inr (pathLast (show 0<2*b by omega))) := rfl
    rw [he,hv]
    exact hnew
  · have he : (none : (D.attach p (2*b) (by omega)).Vertex) = i (.inl none) := rfl
    rw [he,hv]
    exact hroot _

end OrderedBranchPacketData
end ExactPath
