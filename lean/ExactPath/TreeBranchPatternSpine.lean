import ExactPath.TreeBranchPatternStar

/-! # Exact component decomposition along the path between two junctions -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open ComponentQuotient

abbrev spineSet {a b : V} (p : G.Walk a b) : Set V := {v | v ∈ p.support}

/-- The induced graph on an actual simple path has exactly its path coordinates. -/
noncomputable def spineIso (hG : G.IsTree) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    SimpleGraph.pathGraph (p.length+1) ≃g G.induce (spineSet G p) := by
  classical
  let E : p.toSubgraph.coe ≃g G.induce (spineSet G p) :=
    { toEquiv := Equiv.subtypeEquivRight (fun v => p.mem_verts_toSubgraph)
      map_rel_iff' := by
        intro x y
        exact (connected_subgraph_isInduced G hG.isAcyclic p.toSubgraph
          p.toSubgraph_connected).adj.symm }
  exact hp.pathGraphIsoToSubgraph.trans E

@[simp] theorem spineIso_apply_val (hG : G.IsTree) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (i : Fin (p.length+1)) :
    (spineIso G hG p hp i).val = p.getVert i.val := by
  classical
  change p.support[i.val] = p.getVert i.val
  exact p.support_getElem_eq_getVert _

 theorem spine_connected (hG : G.IsTree) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    (G.induce (spineSet G p)).Connected :=
  (spineIso G hG p hp).connected_iff.mp (SimpleGraph.pathGraph_connected p.length)

/-- Cutting exactly the actual spine edges gives a quotient isomorphic to that
same path, retaining the component of every original path vertex. -/
noncomputable def spineQuotientIso (hG : G.IsTree) {a b : V} (p : G.Walk a b) (hp : p.IsPath) :
    SimpleGraph.pathGraph (p.length+1) ≃g quotient G (subtreeEdges G (spineSet G p)) :=
  (spineIso G hG p hp).trans
    (subtreeQuotientIso G (spineSet G p) hG (spine_connected G hG p hp))

@[simp] theorem spineQuotientIso_apply (hG : G.IsTree) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (i : Fin (p.length+1)) :
    spineQuotientIso G hG p hp i =
      componentOf G (subtreeEdges G (spineSet G p)) (p.getVert i.val) := by
  change componentOf G (subtreeEdges G (spineSet G p)) (spineIso G hG p hp i).val = _
  rw [spineIso_apply_val]

 theorem spine_component_injective (hG : G.IsTree) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support)
    (he : componentOf G (subtreeEdges G (spineSet G p)) x =
      componentOf G (subtreeEdges G (spineSet G p)) y) : x = y :=
  congrArg Subtype.val ((subtree_component_bijective G (spineSet G p) hG
    (spine_connected G hG p hp)).1 (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)

/-- An internal spine vertex of degree at most two becomes an actual singleton
component when the spine edges are cut. -/
theorem internal_spine_component_singleton (hG : G.IsTree) {a b x : V}
    (p : G.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support)
    (hxa : x ≠ a) (hxb : x ≠ b) (hd : G.degree x ≤ 2)
    (v : V) (hv : componentOf G (subtreeEdges G (spineSet G p)) v =
      componentOf G (subtreeEdges G (spineSet G p)) x) : v = x := by
  classical
  by_contra hvx
  obtain ⟨y,hy⟩ := (SimpleGraph.ConnectedComponent.exact hv).nonempty_neighborSet_right hvx
  change (G.deleteEdges (subtreeEdges G (spineSet G p))).Adj x y at hy
  rw [SimpleGraph.deleteEdges_adj] at hy
  have hyp : y ∉ p.support := by
    intro hh
    exact hy.2 ((mem_subtreeEdges G (spineSet G p) x y).mpr ⟨hy.1,hx,hh⟩)
  have hh := three_le_degree_of_path_external_neighbor G p hp hx hxa hxb hyp hy.1
  omega

/-- A degree-three endpoint of the junction-to-junction spine retains at most
 degree two in its actual endpoint component. Every other vertex of that
component also retains degree at most two. -/
theorem first_spine_component_degree_le_two (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) (ha : G.degree a ≤ 3)
    (hdeg : ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2)
    (v : Fiber G (subtreeEdges G (spineSet G p))
      (componentOf G (subtreeEdges G (spineSet G p)) a)) :
    (componentGraph G (subtreeEdges G (spineSet G p))
      (componentOf G (subtreeEdges G (spineSet G p)) a)).degree v ≤ 2 := by
  classical
  let F := subtreeEdges G (spineSet G p)
  let d := componentOf G F a
  by_cases hva : v.val = a
  · have hlen : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp (p.not_nil_of_ne hab)
    have ht : p.getVert 1 ∉ d.supp := by
      intro hh
      have he := spine_component_injective G hG p hp (p.getVert_mem_support 1) p.start_mem_support hh
      have hi := (hp.getVert_eq_start_iff (by omega : 1 ≤ p.length)).mp he
      omega
    have hadj : G.Adj v.val (p.getVert 1) := by
      rw [hva]
      simpa using p.adj_getVert_succ (i := 0) hlen
    have hh := induced_degree_add_one_le G d.supp v (p.getVert 1) ht hadj
    have he : G.degree v.val ≤ 3 := by rw [hva]; exact ha
    have hh' : (componentGraph G F d).degree v + 1 ≤ G.degree v.val := by
      simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
        componentGraph] using hh
    change (componentGraph G F d).degree v ≤ 2
    omega
  · have hvb : v.val ≠ b := by
      intro hvb
      have hh : componentOf G F b = componentOf G F a := hvb ▸ v.property
      exact hab (spine_component_injective G hG p hp p.end_mem_support p.start_mem_support hh).symm
    have hh := (induced_degree_le G d.supp v).trans (hdeg v.val hva hvb)
    simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      componentGraph] using hh

/-- An actual path graph presentation of the first endpoint component, with no
canonical component supplied by the caller. -/
theorem first_spine_component_path (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) (ha : G.degree a ≤ 3)
    (hdeg : ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (SimpleGraph.pathGraph n ≃g
      componentGraph G (subtreeEdges G (spineSet G p))
        (componentOf G (subtreeEdges G (spineSet G p)) a)) := by
  classical
  exact exists_pathGraph_iso_of_degree_le_two _
    (componentGraph_isTree G _ hG.isAcyclic _)
    (first_spine_component_degree_le_two G hG p hp hab ha hdeg)

@[simp] theorem spineSet_reverse {a b : V} (p : G.Walk a b) :
    spineSet G p.reverse = spineSet G p := by
  ext v
  simp [spineSet,SimpleGraph.Walk.support_reverse]

 theorem last_spine_component_path (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) (hb : G.degree b ≤ 3)
    (hdeg : ∀ v, v ≠ a → v ≠ b → G.degree v ≤ 2) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (SimpleGraph.pathGraph n ≃g
      componentGraph G (subtreeEdges G (spineSet G p))
        (componentOf G (subtreeEdges G (spineSet G p)) b)) := by
  have hh := first_spine_component_path G hG p.reverse hp.reverse
    hab.symm hb (fun v hvb hva => hdeg v hva hvb)
  rw [spineSet_reverse G p] at hh
  exact hh

 theorem spine_adj_getVert_iff (hG : G.IsTree) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (i j : Fin (p.length+1)) :
    G.Adj (p.getVert i.val) (p.getVert j.val) ↔
      i.val+1 = j.val ∨ j.val+1 = i.val := by
  have hh := (spineIso G hG p hp).map_adj_iff (v := i) (w := j)
  change G.Adj (spineIso G hG p hp i).val (spineIso G hG p hp j).val ↔ _ at hh
  simpa only [spineIso_apply_val,SimpleGraph.pathGraph_adj] using hh

/-- Edges crossing two cut components are precisely selected original edges;
for this cut, both endpoints therefore belong to the actual spine. -/
theorem adj_cross_spine_components (hG : G.IsTree) {a b x y : V}
    (p : G.Walk a b) (hxy : G.Adj x y)
    (hc : componentOf G (subtreeEdges G (spineSet G p)) x ≠
      componentOf G (subtreeEdges G (spineSet G p)) y) :
    x ∈ p.support ∧ y ∈ p.support := by
  have he : s(x,y) ∈ subtreeEdges G (spineSet G p) := by
    by_contra hh
    exact hc (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.deleteEdges_adj.mpr ⟨hxy,hh⟩).reachable)
  exact ((mem_subtreeEdges G (spineSet G p) x y).mp he).2

end ExactPath.TreeBranchPattern
