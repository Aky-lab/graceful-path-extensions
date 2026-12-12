import ExactPath.TreeBranchPatternSpine
import ExactPath.ConnectorGraph

/-! # Exact reassembly along a degree-two connector spine -/
namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
open ComponentQuotient

abbrev spineComponent {a b : V} (p : G.Walk a b) (v : V) :=
  componentOf G (subtreeEdges G (spineSet G p)) v
abbrev SpineLeft {a b : V} (p : G.Walk a b) :=
  Fiber G (subtreeEdges G (spineSet G p)) (spineComponent G p a)
abbrev SpineRight {a b : V} (p : G.Walk a b) :=
  Fiber G (subtreeEdges G (spineSet G p)) (spineComponent G p b)

def spineVertex {a b : V} (p : G.Walk a b) :
    ((SpineLeft G p ⊕ SpineRight G p) ⊕ Fin (p.length-1)) → V
  | .inl (.inl x) => x.val
  | .inl (.inr y) => y.val
  | .inr i => p.getVert (i.val+1)

 theorem spine_internal_ne_first {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (i : Fin (p.length-1)) : p.getVert (i.val+1) ≠ a := by
  intro h
  have hh := (hp.getVert_eq_start_iff (by have := i.isLt; omega)).mp h
  omega

 theorem spine_internal_ne_last {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (i : Fin (p.length-1)) : p.getVert (i.val+1) ≠ b := by
  intro h
  have hh := (hp.getVert_eq_end_iff (by have := i.isLt; omega)).mp h
  have := i.isLt
  omega

 theorem spine_left_ne_right (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) (x : SpineLeft G p) (y : SpineRight G p) :
    x.val ≠ y.val := by
  intro h
  have hc : spineComponent G p a = spineComponent G p b :=
    x.property.symm.trans ((congrArg (spineComponent G p) h).trans y.property)
  exact hab (spine_component_injective G hG p hp p.start_mem_support p.end_mem_support hc)

 theorem spine_left_ne_internal (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (x : SpineLeft G p) (i : Fin (p.length-1)) :
    x.val ≠ p.getVert (i.val+1) := by
  intro h
  have hc : spineComponent G p (p.getVert (i.val+1)) = spineComponent G p a :=
    (congrArg (spineComponent G p) h).symm.trans x.property
  exact spine_internal_ne_first G p hp i
    (spine_component_injective G hG p hp (p.getVert_mem_support _) p.start_mem_support hc)

 theorem spine_right_ne_internal (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (x : SpineRight G p) (i : Fin (p.length-1)) :
    x.val ≠ p.getVert (i.val+1) := by
  intro h
  have hc : spineComponent G p (p.getVert (i.val+1)) = spineComponent G p b :=
    (congrArg (spineComponent G p) h).symm.trans x.property
  exact spine_internal_ne_last G p hp i
    (spine_component_injective G hG p hp (p.getVert_mem_support _) p.end_mem_support hc)

 theorem spineVertex_bijective (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b)
    (hdeg : ∀ x ∈ p.support, x ≠ a → x ≠ b → G.degree x ≤ 2) :
    Function.Bijective (spineVertex G p) := by
  classical
  constructor
  · intro x y h
    rcases x with (x | x) | x <;> rcases y with (y | y) | y
    · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
    · exact (spine_left_ne_right G hG p hp hab x y h).elim
    · exact (spine_left_ne_internal G hG p hp x y h).elim
    · exact (spine_left_ne_right G hG p hp hab y x h.symm).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext h)
    · exact (spine_right_ne_internal G hG p hp x y h).elim
    · exact (spine_left_ne_internal G hG p hp y x h.symm).elim
    · exact (spine_right_ne_internal G hG p hp y x h.symm).elim
    · have hh := hp.getVert_injOn (by have := x.isLt; dsimp; omega)
        (by have := y.isLt; dsimp; omega) h
      exact congrArg Sum.inr (Fin.ext (by omega))
  · intro v
    obtain ⟨z,hz⟩ := subtree_component_surjective G (spineSet G p) hG
      ⟨a,p.start_mem_support⟩ (spineComponent G p v)
    obtain ⟨i,hi,hilen⟩ := p.mem_support_iff_exists_getVert.mp z.property
    have hc : spineComponent G p v = spineComponent G p (p.getVert i) :=
      hz.symm.trans (congrArg (spineComponent G p) hi.symm)
    by_cases hi0 : i = 0
    · subst i
      simp only [SimpleGraph.Walk.getVert_zero] at hc
      exact ⟨.inl (.inl ⟨v,hc⟩),rfl⟩
    · by_cases hil : i = p.length
      · subst i
        simp only [SimpleGraph.Walk.getVert_length] at hc
        exact ⟨.inl (.inr ⟨v,hc⟩),rfl⟩
      · have hxa : p.getVert i ≠ a := fun h => hi0 ((hp.getVert_eq_start_iff hilen).mp h)
        have hxb : p.getVert i ≠ b := fun h => hil ((hp.getVert_eq_end_iff hilen).mp h)
        have hv := internal_spine_component_singleton G hG p hp (p.getVert_mem_support i)
          hxa hxb (hdeg _ (p.getVert_mem_support i) hxa hxb) v hc
        refine ⟨.inr ⟨i-1,by omega⟩,?_⟩
        change p.getVert (i-1+1) = v
        rw [show i-1+1=i by omega]
        exact hv.symm

 theorem spine_left_right_adj_iff (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b) (x : SpineLeft G p) (y : SpineRight G p) :
    G.Adj x.val y.val ↔ p.length-1 = 0 ∧ x.val = a ∧ y.val = b := by
  have hl : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp (p.not_nil_of_ne hab)
  constructor
  · intro hxy
    have hcross : spineComponent G p x.val ≠ spineComponent G p y.val := by
      intro hh
      have he : spineComponent G p a = spineComponent G p b := x.property.symm.trans (hh.trans y.property)
      exact hab (spine_component_injective G hG p hp p.start_mem_support p.end_mem_support he)
    have hm := adj_cross_spine_components G hG p hxy hcross
    have hx := spine_component_injective G hG p hp hm.1 p.start_mem_support x.property
    have hy := spine_component_injective G hG p hp hm.2 p.end_mem_support y.property
    have hh := (spine_adj_getVert_iff G hG p hp ⟨0,by omega⟩ ⟨p.length,by omega⟩).mp
      (by simpa only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length,hx,hy] using hxy)
    exact ⟨by dsimp at hh; omega,hx,hy⟩
  · rintro ⟨hk,hx,hy⟩
    rw [hx,hy]
    exact SimpleGraph.Walk.adj_of_length_eq_one (p := p) (by omega)

 theorem spine_left_internal_adj_iff (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (x : SpineLeft G p) (j : Fin (p.length-1)) :
    G.Adj x.val (p.getVert (j.val+1)) ↔ x.val = a ∧ j.val = 0 := by
  have hj := j.isLt
  constructor
  · intro hxy
    have hcross : spineComponent G p x.val ≠ spineComponent G p (p.getVert (j.val+1)) := by
      intro hh
      exact spine_internal_ne_first G p hp j (spine_component_injective G hG p hp
        (p.getVert_mem_support _) p.start_mem_support (hh.symm.trans x.property))
    have hm := adj_cross_spine_components G hG p hxy hcross
    have hx := spine_component_injective G hG p hp hm.1 p.start_mem_support x.property
    have hh := (spine_adj_getVert_iff G hG p hp ⟨0,by omega⟩ ⟨j.val+1,by omega⟩).mp
      (by simpa only [SimpleGraph.Walk.getVert_zero,hx] using hxy)
    exact ⟨hx,by dsimp at hh; omega⟩
  · rintro ⟨hx,hj0⟩
    rw [hx,hj0]
    simpa using p.adj_getVert_succ (i := 0) (by omega)

 theorem spine_right_internal_adj_iff (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (x : SpineRight G p) (j : Fin (p.length-1)) :
    G.Adj x.val (p.getVert (j.val+1)) ↔ x.val = b ∧ j.val+1 = p.length-1 := by
  have hj := j.isLt
  constructor
  · intro hxy
    have hcross : spineComponent G p x.val ≠ spineComponent G p (p.getVert (j.val+1)) := by
      intro hh
      exact spine_internal_ne_last G p hp j (spine_component_injective G hG p hp
        (p.getVert_mem_support _) p.end_mem_support (hh.symm.trans x.property))
    have hm := adj_cross_spine_components G hG p hxy hcross
    have hx := spine_component_injective G hG p hp hm.1 p.end_mem_support x.property
    have hh := (spine_adj_getVert_iff G hG p hp ⟨p.length,by omega⟩ ⟨j.val+1,by omega⟩).mp
      (by simpa only [SimpleGraph.Walk.getVert_length,hx] using hxy)
    exact ⟨hx,by dsimp at hh; omega⟩
  · rintro ⟨hx,hj0⟩
    rw [hx,hj0]
    have hh := (p.adj_getVert_succ (i := p.length-1) (by omega)).symm
    simpa only [show p.length-1+1=p.length by omega,SimpleGraph.Walk.getVert_length] using hh

/-- Deleting the actual spine edges leaves exactly the two endpoint cores and
one singleton per internal spine vertex. Their exact-length connector is
isomorphic to the original tree by the literal original vertex map. -/
noncomputable def spineConnectorIso (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b)
    (hdeg : ∀ x ∈ p.support, x ≠ a → x ≠ b → G.degree x ≤ 2) :
    connectorGraph
      (componentGraph G (subtreeEdges G (spineSet G p)) (spineComponent G p a))
      (componentGraph G (subtreeEdges G (spineSet G p)) (spineComponent G p b))
      (⟨a,rfl⟩ : SpineLeft G p) (⟨b,rfl⟩ : SpineRight G p) (p.length-1) ≃g G where
  toEquiv := Equiv.ofBijective _ (spineVertex_bijective G hG p hp hab hdeg)
  map_rel_iff' := by
    intro x y
    change G.Adj (spineVertex G p x) (spineVertex G p y) ↔ _
    rcases x with (x | x) | x <;> rcases y with (y | y) | y
    · rfl
    · simpa only [spineVertex,connectorGraph,Subtype.ext_iff] using spine_left_right_adj_iff G hG p hp hab x y
    · simpa only [spineVertex,connectorGraph,Subtype.ext_iff] using spine_left_internal_adj_iff G hG p hp x y
    · rw [G.adj_comm]
      simpa only [spineVertex,connectorGraph,Subtype.ext_iff] using spine_left_right_adj_iff G hG p hp hab y x
    · rfl
    · simpa only [spineVertex,connectorGraph,Subtype.ext_iff] using spine_right_internal_adj_iff G hG p hp x y
    · rw [G.adj_comm]
      simpa only [spineVertex,connectorGraph,Subtype.ext_iff] using spine_left_internal_adj_iff G hG p hp y x
    · rw [G.adj_comm]
      simpa only [spineVertex,connectorGraph,Subtype.ext_iff] using spine_right_internal_adj_iff G hG p hp y x
    · have hx := x.isLt
      have hy := y.isLt
      have hh := spine_adj_getVert_iff G hG p hp ⟨x.val+1,by omega⟩ ⟨y.val+1,by omega⟩
      change G.Adj (p.getVert (x.val+1)) (p.getVert (y.val+1)) ↔
        (SimpleGraph.pathGraph (p.length-1)).Adj x y
      rw [hh,SimpleGraph.pathGraph_adj]
      dsimp
      omega

@[simp] theorem spineConnectorIso_left (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b)
    (hdeg : ∀ x ∈ p.support, x ≠ a → x ≠ b → G.degree x ≤ 2) (x : SpineLeft G p) :
    spineConnectorIso G hG p hp hab hdeg (.inl (.inl x)) = x.val := rfl

@[simp] theorem spineConnectorIso_right (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b)
    (hdeg : ∀ x ∈ p.support, x ≠ a → x ≠ b → G.degree x ≤ 2) (x : SpineRight G p) :
    spineConnectorIso G hG p hp hab hdeg (.inl (.inr x)) = x.val := rfl

@[simp] theorem spineConnectorIso_internal (hG : G.IsTree) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hab : a ≠ b)
    (hdeg : ∀ x ∈ p.support, x ≠ a → x ≠ b → G.degree x ≤ 2) (i : Fin (p.length-1)) :
    spineConnectorIso G hG p hp hab hdeg (.inr i) = p.getVert (i.val+1) := rfl

end ExactPath.TreeBranchPattern
