import ExactPath.TreeBranchPatternSpine

/-! # Coordinates derived from an actual caterpillar spine

The input is an actual simple path and the source condition that every vertex
outside it is a single pendant. The coordinate bijection and every adjacency
case are proved, rather than supplied as a graph representation.
-/
namespace ExactPath.ValleyPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open TreeBranchPattern

structure Spine where
  left : V
  right : V
  walk : G.Walk left right
  simple : walk.IsPath
  pendant : ∀ v, v ∉ walk.support →
    ∃ w, w ∈ walk.support ∧ G.Adj v w ∧ ∀ x, G.Adj v x → x = w

namespace Spine
variable (P : Spine G)
abbrev Off := {v : V // v ∉ P.walk.support}
abbrev Coordinates := Fin (P.walk.length+1) ⊕ P.Off

noncomputable def vertexEquiv (hG : G.IsTree) : P.Coordinates ≃ V := by
  classical
  exact (Equiv.sumCongr (spineIso G hG P.walk P.simple).toEquiv (Equiv.refl _)).trans
    (Equiv.sumCompl (fun v => v ∈ P.walk.support))

@[simp] theorem vertexEquiv_left (hG : G.IsTree) (i : Fin (P.walk.length+1)) :
    P.vertexEquiv G hG (.inl i) = P.walk.getVert i.val :=
  spineIso_apply_val G hG P.walk P.simple i

@[simp] theorem vertexEquiv_right (hG : G.IsTree) (v : P.Off) :
    P.vertexEquiv G hG (.inr v) = v.val := rfl

/-- The unique attachment vertex, selected from the actual source condition. -/
noncomputable def attachment (v : P.Off) : V := (P.pendant v.val v.property).choose

theorem attachment_mem (v : P.Off) : P.attachment G v ∈ P.walk.support :=
  (P.pendant v.val v.property).choose_spec.1

theorem attachment_adj (v : P.Off) : G.Adj v.val (P.attachment G v) :=
  (P.pendant v.val v.property).choose_spec.2.1

theorem neighbor_eq_attachment (v : P.Off) {x : V} (h : G.Adj v.val x) :
    x = P.attachment G v := (P.pendant v.val v.property).choose_spec.2.2 x h

noncomputable def attachmentIndex (hG : G.IsTree) (v : P.Off) : Fin (P.walk.length+1) :=
  (spineIso G hG P.walk P.simple).symm ⟨P.attachment G v,P.attachment_mem G v⟩

@[simp] theorem getVert_attachmentIndex (hG : G.IsTree) (v : P.Off) :
    P.walk.getVert (P.attachmentIndex G hG v).val = P.attachment G v := by
  rw [← spineIso_apply_val G hG P.walk P.simple]
  exact congrArg Subtype.val ((spineIso G hG P.walk P.simple).apply_symm_apply _)

/-- The spine coordinate relation is the actual consecutive path relation. -/
theorem spine_adj_iff (hG : G.IsTree) (i j : Fin (P.walk.length+1)) :
    G.Adj (P.walk.getVert i.val) (P.walk.getVert j.val) ↔
      i.val+1=j.val ∨ j.val+1=i.val := by
  rw [← spineIso_apply_val G hG P.walk P.simple,
    ← spineIso_apply_val G hG P.walk P.simple]
  exact (spineIso G hG P.walk P.simple).map_rel_iff.trans SimpleGraph.pathGraph_adj

/-- Every off-spine vertex has exactly its computed attachment coordinate. -/
theorem off_spine_adj_iff (hG : G.IsTree) (v : P.Off) (i : Fin (P.walk.length+1)) :
    G.Adj v.val (P.walk.getVert i.val) ↔ i = P.attachmentIndex G hG v := by
  constructor
  · intro h
    apply (spineIso G hG P.walk P.simple).injective
    apply Subtype.ext
    simp only [spineIso_apply_val]
    rw [getVert_attachmentIndex]
    exact P.neighbor_eq_attachment G v h
  · rintro rfl
    rw [getVert_attachmentIndex]
    exact P.attachment_adj G v

theorem no_off_off_adj (v w : P.Off) : ¬G.Adj v.val w.val := by
  intro h
  exact w.property ((P.neighbor_eq_attachment G v h).symm ▸ P.attachment_mem G v)

/-- A path with exactly the actual single pendant vertices, indexed at their
proved attachment sites. This graph is constructed from the source path. -/
noncomputable def coordinateGraph (hG : G.IsTree) : SimpleGraph P.Coordinates where
  Adj x y := match x,y with
    | .inl i,.inl j => (SimpleGraph.pathGraph (P.walk.length+1)).Adj i j
    | .inl i,.inr v => i = P.attachmentIndex G hG v
    | .inr v,.inl i => i = P.attachmentIndex G hG v
    | .inr _,.inr _ => False
  symm := by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h
  loopless := ⟨by
    intro x
    cases x
    · exact SimpleGraph.irrefl _
    · exact id⟩

/-- The actual source caterpillar is isomorphic to its computed coordinates.
The isomorphism is a conclusion, and its map fixes all original vertex names. -/
noncomputable def coordinateIso (hG : G.IsTree) : P.coordinateGraph G hG ≃g G where
  toEquiv := P.vertexEquiv G hG
  map_rel_iff' := by
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simpa only [vertexEquiv_left,coordinateGraph,SimpleGraph.pathGraph_adj] using
          P.spine_adj_iff G hG i j
      | inr v =>
        simpa only [vertexEquiv_left,vertexEquiv_right,coordinateGraph,
          SimpleGraph.adj_comm] using P.off_spine_adj_iff G hG v i
    | inr v =>
      cases y with
      | inl i =>
        simpa only [vertexEquiv_left,vertexEquiv_right,coordinateGraph] using
          P.off_spine_adj_iff G hG v i
      | inr w =>
        simp only [vertexEquiv_right,coordinateGraph,iff_false]
        exact P.no_off_off_adj G v w

end Spine
end ExactPath.ValleyPattern
