import ExactPath.TreeBranchPatternSubtree
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # Actual path classification of finite trees without junctions -/
namespace ExactPath.TreeBranchPattern

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An internal vertex of a simple path with a neighbor outside that path is a
junction of degree at least three in the original graph. -/
theorem three_le_degree_of_path_external_neighbor {a b x y : V}
    (p : G.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support)
    (hxa : x ≠ a) (hxb : x ≠ b) (hy : y ∉ p.support) (hxy : G.Adj x y) :
    3 ≤ G.degree x := by
  classical
  obtain ⟨i,hi,hilen⟩ := p.mem_support_iff_exists_getVert.mp hx
  have hi0 : 0 < i := by
    by_contra hh
    have : i = 0 := by omega
    subst i
    simp only [SimpleGraph.Walk.getVert_zero] at hi
    exact hxa hi.symm
  have hil : i < p.length := by
    by_contra hh
    have : i = p.length := by omega
    subst i
    simp only [SimpleGraph.Walk.getVert_length] at hi
    exact hxb hi.symm
  let l := p.getVert (i-1)
  let r := p.getVert (i+1)
  have hlr : l ≠ r := by
    intro h
    have hh := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h
    omega
  have hyl : y ≠ l := fun h => hy (h ▸ p.getVert_mem_support (i-1))
  have hyr : y ≠ r := fun h => hy (h ▸ p.getVert_mem_support (i+1))
  have hxl : G.Adj x l := by
    have hh := (p.adj_getVert_succ (i := i-1) (by omega)).symm
    simpa only [show i-1+1=i by omega, hi] using hh
  have hxr : G.Adj x r := by simpa only [hi] using p.adj_getVert_succ hil
  have hs : ({y,l,r} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa using (show G.Adj x _ from by assumption)
  have hh := Finset.card_le_card hs
  simpa [hyl,hyr,hlr] using hh

/-- A longest simple path in a finite tree of maximum degree two contains every
original vertex. -/
theorem exists_spanning_path_of_degree_le_two (hG : G.IsTree)
    (hdeg : ∀ v, G.degree v ≤ 2) :
    ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ ∀ v, v ∈ p.support := by
  classical
  letI : Nonempty V := hG.connected.nonempty
  obtain ⟨a,b,p,hp,hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hclosed : ∀ x ∈ p.support, ∀ y, G.Adj x y → y ∈ p.support := by
    intro x hx y hxy
    by_contra hy
    by_cases hxa : x = a
    · subst x
      have hh := hmax y b (.cons hxy.symm p) (hp.cons hy)
      simp only [SimpleGraph.Walk.length_cons] at hh
      omega
    · by_cases hxb : x = b
      · subst x
        have hh := hmax a y (p.concat hxy) (hp.concat hy hxy)
        simp only [SimpleGraph.Walk.length_concat] at hh
        omega
      · have hh := three_le_degree_of_path_external_neighbor G p hp hx hxa hxb hy hxy
        have hd := hdeg x
        omega
  refine ⟨a,b,p,hp,?_⟩
  intro v
  obtain ⟨q⟩ := hG.connected a v
  have hwalk : ∀ {x y : V}, (q : G.Walk x y) → x ∈ p.support → y ∈ p.support := by
    intro x y q
    induction q with
    | nil => exact id
    | cons h q ih => intro hx; exact ih (hclosed _ hx _ h)
  exact hwalk q p.start_mem_support

/-- The explicit vertex bijection from a spanning path subgraph back to the
original tree. Its vertex map forgets only the membership proof. -/
noncomputable def spanningPathIso (hG : G.IsTree) {a b : V} (p : G.Walk a b)
    (hspan : ∀ v, v ∈ p.support) : p.toSubgraph.coe ≃g G where
  toEquiv := Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun v =>
    ⟨⟨v,p.mem_verts_toSubgraph.mpr (hspan v)⟩,rfl⟩⟩
  map_rel_iff' := by
    intro x y
    exact (connected_subgraph_isInduced G hG.isAcyclic p.toSubgraph
      p.toSubgraph_connected).adj.symm

/-- A finite tree with no degree-three junction is explicitly isomorphic to an
ordinary path graph. This includes the one-vertex tree. -/
theorem exists_pathGraph_iso_of_degree_le_two (hG : G.IsTree)
    (hdeg : ∀ v, G.degree v ≤ 2) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (SimpleGraph.pathGraph n ≃g G) := by
  classical
  obtain ⟨a,b,p,hp,hspan⟩ := exists_spanning_path_of_degree_le_two G hG hdeg
  exact ⟨p.length+1,by omega,⟨hp.pathGraphIsoToSubgraph.trans (spanningPathIso G hG p hspan)⟩⟩

/-- Internal path vertices have two distinct actual neighbors. -/
theorem two_le_degree_of_path_internal {a b x : V}
    (p : G.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support)
    (hxa : x ≠ a) (hxb : x ≠ b) : 2 ≤ G.degree x := by
  classical
  obtain ⟨i,hi,hilen⟩ := p.mem_support_iff_exists_getVert.mp hx
  have hi0 : 0 < i := by
    by_contra hh
    have : i = 0 := by omega
    subst i
    simp only [SimpleGraph.Walk.getVert_zero] at hi
    exact hxa hi.symm
  have hil : i < p.length := by
    by_contra hh
    have : i = p.length := by omega
    subst i
    simp only [SimpleGraph.Walk.getVert_length] at hi
    exact hxb hi.symm
  let l := p.getVert (i-1)
  let r := p.getVert (i+1)
  have hlr : l ≠ r := by
    intro h
    have hh := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) h
    omega
  have hxl : G.Adj x l := by
    have hh := (p.adj_getVert_succ (i := i-1) (by omega)).symm
    simpa only [show i-1+1=i by omega,hi] using hh
  have hxr : G.Adj x r := by simpa only [hi] using p.adj_getVert_succ hil
  have hs : ({l,r} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simpa using (show G.Adj x _ from by assumption)
  have hh := Finset.card_le_card hs
  simpa [hlr] using hh

/-- A specified vertex of degree at most one can be the first vertex of the
actual spanning path. This includes a specified singleton root. -/
theorem exists_spanning_path_from_of_degree_le_two (hG : G.IsTree)
    (hdeg : ∀ v, G.degree v ≤ 2) (r : V) (hr : G.degree r ≤ 1) :
    ∃ (b : V) (p : G.Walk r b), p.IsPath ∧ ∀ v, v ∈ p.support := by
  classical
  obtain ⟨a,b,p,hp,hspan⟩ := exists_spanning_path_of_degree_le_two G hG hdeg
  by_cases hra : r = a
  · subst r; exact ⟨b,p,hp,hspan⟩
  · by_cases hrb : r = b
    · subst r
      exact ⟨a,p.reverse,hp.reverse,by simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse] using hspan⟩
    · have hh := two_le_degree_of_path_internal G p hp (hspan r) hra hrb
      omega

/-- Path coordinates on original vertices. -/
noncomputable def pathCoordinatesIso (hG : G.IsTree) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (hspan : ∀ v, v ∈ p.support) :
    SimpleGraph.pathGraph (p.length+1) ≃g G := by
  classical
  exact hp.pathGraphIsoToSubgraph.trans (spanningPathIso G hG p hspan)

@[simp] theorem pathCoordinatesIso_apply (hG : G.IsTree) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (hspan : ∀ v, v ∈ p.support) (i : Fin (p.length+1)) :
    pathCoordinatesIso G hG p hp hspan i = p.getVert i.val := by
  classical
  change p.support[i.val] = p.getVert i.val
  exact p.support_getElem_eq_getVert _

/-- Endpoint-rooted classification with an explicit isomorphism preserving the
specified original root and every path coordinate. -/
theorem exists_rooted_pathGraph_iso_of_degree_le_two (hG : G.IsTree)
    (hdeg : ∀ v, G.degree v ≤ 2) (r : V) (hr : G.degree r ≤ 1) :
    ∃ (n : ℕ) (hn : 0 < n) (E : SimpleGraph.pathGraph n ≃g G), E ⟨0,hn⟩ = r := by
  classical
  obtain ⟨b,p,hp,hspan⟩ := exists_spanning_path_from_of_degree_le_two G hG hdeg r hr
  refine ⟨p.length+1,by omega,pathCoordinatesIso G hG p hp hspan,?_⟩
  simp

/-- If only two vertices may be nonleaves, they are adjacent in an actual tree. -/
theorem junctions_adj_of_other_vertices_leaves (hG : G.IsTree) (a b : V) (hab : a ≠ b)
    (hother : ∀ v, v ≠ a → v ≠ b → G.degree v = 1) : G.Adj a b := by
  classical
  apply (hG.connected a b).elim_path
  intro p
  have hp0 : 0 < p.val.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp (p.val.not_nil_of_ne hab)
  by_cases hl : p.val.length = 1
  · exact SimpleGraph.Walk.adj_of_length_eq_one hl
  · have hl' : 1 < p.val.length := by omega
    let x := p.val.getVert 1
    have hxa : x ≠ a := by
      intro h
      have hh := (p.property.getVert_eq_start_iff (by omega : 1 ≤ p.val.length)).mp h
      omega
    have hxb : x ≠ b := by
      intro h
      have hh := (p.property.getVert_eq_end_iff (by omega : 1 ≤ p.val.length)).mp h
      omega
    have hd := two_le_degree_of_path_internal G p.val p.property
      (p.val.getVert_mem_support 1) hxa hxb
    have he := hother x hxa hxb
    dsimp [x] at he
    omega

end ExactPath.TreeBranchPattern
