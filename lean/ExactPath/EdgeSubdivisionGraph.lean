import ExactPath.ConnectorGraph

/-! Delete one actual tree edge and keep the identities of its two components. -/
namespace ExactPath
universe u
variable {V : Type u}

/-- The graph with the specified unordered edge removed. -/
def edgeDeleted (G : SimpleGraph V) (r w : V) : SimpleGraph V := G.deleteEdges {s(r,w)}

/-- Replace one edge by a path with exactly `k` new internal vertices. -/
def subdivideEdge (G : SimpleGraph V) (r w : V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl a, .inl b => (edgeDeleted G r w).Adj a b ∨
        (a≠b ∧ k=0 ∧ ((a=r ∧ b=w) ∨ (a=w ∧ b=r)))
    | .inl a, .inr j => (a=r ∧ j.val=0) ∨ (a=w ∧ j.val+1=k)
    | .inr i, .inl b => (b=r ∧ i.val=0) ∨ (b=w ∧ i.val+1=k)
    | .inr i, .inr j => (SimpleGraph.pathGraph k).Adj i j
  symm := by
    intro a b
    cases a <;> cases b <;> simp_all [SimpleGraph.adj_comm, and_comm, or_comm, ne_comm]
  loopless := ⟨by intro a; cases a <;> simp⟩

/-- Crossing an ordinary old edge preserves one of the two deleted-edge sides. -/
theorem edgeDeleted_cover (G : SimpleGraph V) (r w : V) (hG : G.Connected) (x : V) :
    (edgeDeleted G r w).Reachable r x ∨ (edgeDeleted G r w).Reachable w x := by
  have walkCover : ∀ {a b : V} (p : G.Walk a b),
      ((edgeDeleted G r w).Reachable r a ∨ (edgeDeleted G r w).Reachable w a) →
      ((edgeDeleted G r w).Reachable r b ∨ (edgeDeleted G r w).Reachable w b) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      by_cases he : s(a,b)=s(r,w)
      · rcases Sym2.eq_iff.mp he with ⟨har,hbw⟩ | ⟨haw,hbr⟩
        · subst b; exact Or.inr (SimpleGraph.Reachable.refl _)
        · subst b; exact Or.inl (SimpleGraph.Reachable.refl _)
      · have hd : (edgeDeleted G r w).Adj a b := by
          simp only [edgeDeleted, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hab,he⟩
        exact ha.elim (fun h => Or.inl (h.trans hd.reachable))
          (fun h => Or.inr (h.trans hd.reachable))
  obtain ⟨p⟩ := hG r x
  exact walkCover p (Or.inl (SimpleGraph.Reachable.refl _))

/-- The two endpoint components are disjoint in a tree. -/
theorem edgeDeleted_separates (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w) : ¬(edgeDeleted G r w).Reachable r w := by
  exact (SimpleGraph.isBridge_iff.mp
    ((SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) hrw)).2

def edgeLeft (G : SimpleGraph V) (r w : V) := (edgeDeleted G r w).connectedComponentMk r

def edgeRight (G : SimpleGraph V) (r w : V) := (edgeDeleted G r w).connectedComponentMk w

@[simp] theorem mem_edgeLeft (G : SimpleGraph V) (r w x : V) :
    x∈(edgeLeft G r w).supp ↔ (edgeDeleted G r w).Reachable r x := by
  simp only [edgeLeft, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]

@[simp] theorem mem_edgeRight (G : SimpleGraph V) (r w x : V) :
    x∈(edgeRight G r w).supp ↔ (edgeDeleted G r w).Reachable w x := by
  simp only [edgeRight, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]

/-- Each component retains actual old vertex identities. -/
noncomputable def edgeComponentEquiv (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w) : (edgeLeft G r w) ⊕ (edgeRight G r w) ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · intro a b h
      cases a with
      | inl a => cases b with
        | inl b => exact congrArg Sum.inl (Subtype.ext h)
        | inr b =>
          change a.val=b.val at h
          have ha := (mem_edgeLeft G r w a.val).mp a.property
          have hb := (mem_edgeRight G r w b.val).mp b.property
          exact False.elim (edgeDeleted_separates G r w hG hrw (ha.trans (h.symm ▸ hb.symm)))
      | inr a => cases b with
        | inl b =>
          change a.val=b.val at h
          have ha := (mem_edgeRight G r w a.val).mp a.property
          have hb := (mem_edgeLeft G r w b.val).mp b.property
          exact False.elim (edgeDeleted_separates G r w hG hrw (hb.trans (h ▸ ha.symm)))
        | inr b => exact congrArg Sum.inr (Subtype.ext h)
    · intro x
      rcases edgeDeleted_cover G r w hG.connected x with h | h
      · exact ⟨.inl ⟨x,(mem_edgeLeft G r w x).mpr h⟩,rfl⟩
      · exact ⟨.inr ⟨x,(mem_edgeRight G r w x).mpr h⟩,rfl⟩)

@[simp] theorem edgeComponentEquiv_left (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w) (a : edgeLeft G r w) :
    edgeComponentEquiv G r w hG hrw (.inl a)=a.val := rfl
@[simp] theorem edgeComponentEquiv_right (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w) (a : edgeRight G r w) :
    edgeComponentEquiv G r w hG hrw (.inr a)=a.val := rfl

theorem edgeLeft_isTree (G : SimpleGraph V) (r w : V) (hG : G.IsTree) :
    (edgeLeft G r w).toSimpleGraph.IsTree :=
  ⟨(edgeLeft G r w).connected_toSimpleGraph,
    (SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le _) hG.isAcyclic).induce _⟩

theorem edgeRight_isTree (G : SimpleGraph V) (r w : V) (hG : G.IsTree) :
    (edgeRight G r w).toSimpleGraph.IsTree :=
  ⟨(edgeRight G r w).connected_toSimpleGraph,
    (SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le _) hG.isAcyclic).induce _⟩

def edgeLeftRoot (G : SimpleGraph V) (r w : V) : edgeLeft G r w := ⟨r,rfl⟩
def edgeRightRoot (G : SimpleGraph V) (r w : V) : edgeRight G r w := ⟨w,rfl⟩

theorem edgeLeft_not_right (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w) (a : edgeLeft G r w) : a.val≠w := by
  intro ha
  have h := (mem_edgeLeft G r w a.val).mp a.property
  apply edgeDeleted_separates G r w hG hrw
  simpa only [ha] using h

theorem edgeRight_not_left (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w) (a : edgeRight G r w) : a.val≠r := by
  intro ha
  have h := (mem_edgeRight G r w a.val).mp a.property
  apply edgeDeleted_separates G r w hG hrw
  simpa only [ha] using h.symm

theorem edgeLeft_right_ne (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w)
    (a : edgeLeft G r w) (b : edgeRight G r w) : a.val≠b.val := by
  intro h
  have ha := (mem_edgeLeft G r w a.val).mp a.property
  have hb := (mem_edgeRight G r w b.val).mp b.property
  exact edgeDeleted_separates G r w hG hrw (ha.trans (h.symm ▸ hb.symm))

theorem edgeLeft_right_not_adj (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w)
    (a : edgeLeft G r w) (b : edgeRight G r w) :
    ¬(edgeDeleted G r w).Adj a.val b.val := by
  intro h
  have ha := (mem_edgeLeft G r w a.val).mp a.property
  have hb := (mem_edgeRight G r w b.val).mp b.property
  exact edgeDeleted_separates G r w hG hrw (ha.trans (h.reachable.trans hb.symm))

/-- The literal subdivision of a selected old edge is exactly the connector
between the two actual components of its deletion. -/
noncomputable def edgeSubdivisionIso (G : SimpleGraph V) (r w : V)
    (hG : G.IsTree) (hrw : G.Adj r w) (k : ℕ) :
    connectorGraph (edgeLeft G r w).toSimpleGraph (edgeRight G r w).toSimpleGraph
      (edgeLeftRoot G r w) (edgeRightRoot G r w) k ≃g subdivideEdge G r w k where
  toEquiv := Equiv.sumCongr (edgeComponentEquiv G r w hG hrw) (Equiv.refl _)
  map_rel_iff' := by
    intro a b
    have hL := edgeLeft_not_right G r w hG hrw
    have hR := edgeRight_not_left G r w hG hrw
    have hne := edgeLeft_right_ne G r w hG hrw
    have hcross := edgeLeft_right_not_adj G r w hG hrw
    rcases a with (a|a)|a <;> rcases b with (b|b)|b <;>
      simp only [Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl, Sum.map_inr,
        edgeComponentEquiv_left, edgeComponentEquiv_right]
    all_goals
      dsimp only [connectorGraph, subdivideEdge,
        SimpleGraph.ConnectedComponent.toSimpleGraph, edgeLeftRoot, edgeRightRoot]
      try simp only [SimpleGraph.induce_adj, Subtype.ext_iff, hL, hR, hcross,
        false_and, and_false, false_or, or_false]
    case inl.inl.inl.inr =>
      exact ⟨fun h => h.2, fun h => ⟨hne a b,h⟩⟩
    case inl.inr.inl.inl =>
      have hn : a.val≠b.val := (hne b a).symm
      have hc : ¬(edgeDeleted G r w).Adj a.val b.val := fun h => hcross b a h.symm
      simp only [hc,false_or]
      tauto

end ExactPath
