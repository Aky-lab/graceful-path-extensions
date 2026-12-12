import ExactPath.OrderedPatternRootGate

/-! # Actual branch-side inheritance

Side constancy is expressed by incidence at every nonroot vertex. Thus sides
may differ only at the root; this is precisely a partition of root branches.
-/
namespace ExactPath.OrderedPattern
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Edges meeting away from the root have the same side. -/
def RootSides (r : V) (side : G.edgeSet → Bool) : Prop :=
  ∀ (e f : G.edgeSet) (v : V), v ∈ e.val → v ∈ f.val → v ≠ r → side e = side f

 theorem side_eq_along_walk (r : V) (side : G.edgeSet → Bool) (hs : RootSides G r side)
    {x y : V} (w : G.Walk x y) (avoid : ∀v ∈ w.support, v ≠ r)
    (e f : G.edgeSet) (he : x ∈ e.val) (hf : y ∈ f.val) : side e = side f := by
  induction w generalizing e with
  | nil => exact hs e f _ he hf (avoid _ (by simp))
  | @cons x y z h w ih =>
    let g : G.edgeSet := ⟨s(x,y),h⟩
    apply (hs e g x he (by simp [g]) (avoid x (by simp))).trans
    exact ih (fun v hv => avoid v (w.support_subset_support_cons h hv)) g (by simp [g]) hf

/-- A walk in a contraction class not containing the root never visits it. -/
theorem remainder_walk_avoids_root (K : Set (Sym2 V)) (r : V) {x y : V}
    (w : (remainder G K).Walk x y) (hx : componentOf G K x ≠ componentOf G K r) :
    ∀v ∈ (w.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le K))).support, v ≠ r := by
  classical
  intro v hv hvr
  subst v
  have hm : r ∈ w.support := by
    rw [SimpleGraph.Walk.support_map,List.mem_map] at hv
    obtain ⟨z,hz,hzr⟩ := hv
    change z=r at hzr
    exact hzr ▸ hz
  have hreach := (w.takeUntil r hm).reachable
  exact hx (SimpleGraph.ConnectedComponent.sound hreach)

/-- Contracting any set of edges leaves each new root branch on one inherited
side, even when one old root branch splits into several new branches. -/
theorem contraction_side_eq (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) (r : V) (side : G.edgeSet → Bool)
    (hs : RootSides G r side) (e f : K) (d : Component G K)
    (he : d ∈ e.val.map (componentOf G K)) (hf : d ∈ f.val.map (componentOf G K))
    (hd : d ≠ componentOf G K r) :
    side ⟨e.val,hK e.property⟩ = side ⟨f.val,hK f.property⟩ := by
  obtain ⟨x,hx,hxd⟩ := Sym2.mem_map.mp he
  obtain ⟨y,hy,hyd⟩ := Sym2.mem_map.mp hf
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hxd.trans hyd.symm)
  exact side_eq_along_walk G r side hs
    (w.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le K)))
    (remainder_walk_avoids_root G K r w (fun h => hd (hxd.symm.trans h)))
    ⟨e.val,hK e.property⟩ ⟨f.val,hK f.property⟩ hx hy

/-- Side names transported by the proved original-edge bijection. -/
noncomputable def quotientSide (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) (side : G.edgeSet → Bool) (e : (quotient G K).edgeSet) : Bool :=
  let a := (selectedEdgeEquiv G K hG hK).symm e
  side ⟨a.val,hK a.property⟩

 theorem quotient_rootSides (K : Set (Sym2 V)) (hG : G.IsAcyclic)
    (hK : K ⊆ G.edgeSet) (r : V) (side : G.edgeSet → Bool)
    (hs : RootSides G r side) :
    RootSides (quotient G K) (componentOf G K r) (quotientSide G K hG hK side) := by
  intro e f d he hf hd
  apply contraction_side_eq G K hG hK r side hs
    ((selectedEdgeEquiv G K hG hK).symm e)
    ((selectedEdgeEquiv G K hG hK).symm f) d _ _ hd
  · have hh := congrArg Subtype.val ((selectedEdgeEquiv G K hG hK).apply_symm_apply e)
    rw [selectedEdgeEquiv_val] at hh
    simpa only [hh] using he
  · have hh := congrArg Subtype.val ((selectedEdgeEquiv G K hG hK).apply_symm_apply f)
    rw [selectedEdgeEquiv_val] at hh
    simpa only [hh] using hf

variable (F : Set (Sym2 V)) (c : Component G F)

/-- The side of an actual local edge is its original edge's side. -/
def componentSide (side : G.edgeSet → Bool) (e : (componentGraph G F c).edgeSet) : Bool :=
  side ⟨e.val.map Subtype.val, internalEdges_subset G F c ⟨e.val,e.property,rfl⟩⟩

/-- Incidence-side compatibility is inherited at the actual nearest root. -/
theorem component_rootSides [Finite V] (hG : G.IsTree) (r : V)
    (side : G.edgeSet → Bool) (hs : RootSides G r side) :
    RootSides (componentGraph G F c) (componentRoot G F c hG r)
      (componentSide G F c side) := by
  intro e f v he hf hv
  apply hs _ _ v.val (Sym2.mem_map.mpr ⟨v,he,rfl⟩) (Sym2.mem_map.mpr ⟨v,hf,rfl⟩)
  intro hvr
  apply hv
  apply (internalVertex_bijective G F c hG).injective
  change componentOf G (internalEdges G F c) v.val = _
  rw [hvr]
  exact (componentRoot_eq G F c hG r).symm

/-- Every edge in a component not containing the old root has a single
inherited side. The witness walk is in the actual component graph. -/
theorem component_single_side (hG : G.IsAcyclic) (r : V) (hr : r ∉ c.supp)
    (side : G.edgeSet → Bool) (hs : RootSides G r side)
    (e f : (componentGraph G F c).edgeSet) :
    componentSide G F c side e = componentSide G F c side f := by
  let x := e.val.out.1
  let y := f.val.out.1
  have hx : x ∈ e.val := e.val.out_eq ▸ (by simp [x] : x ∈ s(e.val.out.1,e.val.out.2))
  have hy : y ∈ f.val := f.val.out_eq ▸ (by simp [y] : y ∈ s(f.val.out.1,f.val.out.2))
  obtain ⟨w⟩ := (componentGraph_isTree G F hG c).connected x y
  let inc : componentGraph G F c →g G := ⟨Subtype.val,fun h => h⟩
  apply side_eq_along_walk G r side hs (w.map inc)
  · intro v hv hvr
    rw [SimpleGraph.Walk.support_map,List.mem_map] at hv
    obtain ⟨z,_,hz⟩ := hv
    exact hr (by simpa only [← hvr,← hz] using z.property)
  · exact Sym2.mem_map.mpr ⟨x,hx,rfl⟩
  · exact Sym2.mem_map.mpr ⟨y,hy,rfl⟩

end ExactPath.OrderedPattern
