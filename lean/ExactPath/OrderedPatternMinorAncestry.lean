import ExactPath.OrderedPatternComponentRoot

/-! # Exact ancestry in a minor component with its intrinsic root -/
namespace ExactPath.OrderedPattern
open ComponentQuotient
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Deleting the same edge identity commutes with an actual graph isomorphism. -/
def deletionIso (A : G ≃g H) (e : Sym2 V) :
    G.deleteEdges {e} ≃g H.deleteEdges {e.map A} where
  toEquiv := A.toEquiv
  map_rel_iff' := by
    intro x y
    change (H.deleteEdges {e.map A}).Adj (A x) (A y) ↔ _
    simp only [SimpleGraph.deleteEdges_adj,Set.mem_singleton_iff,A.map_rel_iff]
    have he : s(A x,A y)=e.map A ↔ s(x,y)=e := by
      constructor
      · intro h
        apply Sym2.map.injective A.injective
        exact h
      · intro h; exact congrArg (Sym2.map A) h
    rw [he]

 theorem iso_strictAncestor_iff (A : G ≃g H) (r : V) (e f : Sym2 V) :
    StrictAncestor H (A r) (e.map A) (f.map A) ↔ StrictAncestor G r e f := by
  induction f using Sym2.inductionOn with
  | _ x y =>
    have hn : e.map A ≠ (s(x,y)).map A ↔ e ≠ s(x,y) :=
      not_congr (Sym2.map.injective A.injective).eq_iff
    simp only [StrictAncestor,Sym2.map_mk,Sym2.mem_iff,forall_eq_or_imp,forall_eq] at *
    rw [hn]
    exact and_congr_right (fun _ => and_congr
      (not_congr ((deletionIso A e).reachable_iff))
      (not_congr ((deletionIso A e).reachable_iff)))

variable (G) (F : Set (Sym2 V)) (c : Component G F)

/-- The induced minor component inherits exactly the original strict ancestry.
Its root is constructed from the old root and the actual component, with no
root, ancestry, orientation, or graph-isomorphism provider in the premises. -/
theorem component_strictAncestor_iff [Finite V] (hG : G.IsTree) (r : V)
    (e f : (componentGraph G F c).edgeSet) :
    StrictAncestor (componentGraph G F c) (componentRoot G F c hG r) e.val f.val ↔
    StrictAncestor G r (e.val.map Subtype.val) (f.val.map Subtype.val) := by
  have hi := iso_strictAncestor_iff (internalQuotientIso G F c hG)
    (componentRoot G F c hG r) e.val f.val
  have hc := contraction_strictAncestor_iff G (internalEdges G F c) hG.isAcyclic
    (internalEdges_subset G F c) r
    (show e.val.map Subtype.val ∈ internalEdges G F c from ⟨e.val,e.property,rfl⟩)
    (show f.val.map Subtype.val ∈ internalEdges G F c from ⟨f.val,f.property,rfl⟩)
  have hroot : (internalQuotientIso G F c hG) (componentRoot G F c hG r) =
      componentOf G (internalEdges G F c) r := componentRoot_eq G F c hG r
  rw [hroot] at hi
  have he : e.val.map (internalQuotientIso G F c hG) =
      (e.val.map Subtype.val).map (componentOf G (internalEdges G F c)) := by
    rw [Sym2.map_map]; rfl
  have hf : f.val.map (internalQuotientIso G F c hG) =
      (f.val.map Subtype.val).map (componentOf G (internalEdges G F c)) := by
    rw [Sym2.map_map]; rfl
  rw [he,hf] at hi
  exact hi.symm.trans hc

/-- If the old root already belongs to the component it is retained literally. -/
theorem componentRoot_of_mem [Finite V] (hG : G.IsTree) (r : V) (hr : r ∈ c.supp) :
    componentRoot G F c hG r = ⟨r,hr⟩ := by
  apply (internalVertex_bijective G F c hG).injective
  exact componentRoot_eq G F c hG r

end ExactPath.OrderedPattern
