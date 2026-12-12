import ExactPath.OrderedPatternContraction

/-! # The intrinsic root of an actual minor component

Contracting all edges outside a cut component gives back precisely its induced
graph. Consequently the old root determines a vertex of the component without
any root or graph-isomorphism provider.
-/
namespace ExactPath.OrderedPattern
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V)) (c : Component G F)

/-- Original edge identities internal to the chosen actual cut component. -/
def internalEdges : Set (Sym2 V) :=
  Sym2.map (Subtype.val : Fiber G F c → V) '' (componentGraph G F c).edgeSet

 theorem internalEdges_subset : internalEdges G F c ⊆ G.edgeSet := by
  rintro e ⟨a,ha,rfl⟩
  induction a using Sym2.inductionOn with
  | _ x y => exact ha

 theorem internalEdges_endpoints {x y : V} (h : s(x,y) ∈ internalEdges G F c) :
    x ∈ c.supp ∧ y ∈ c.supp := by
  obtain ⟨a,_,ha⟩ := h
  induction a using Sym2.inductionOn with
  | _ a b =>
    simp only [Sym2.map_mk,Sym2.eq_iff] at ha
    rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨a.property,b.property⟩
    · exact ⟨b.property,a.property⟩

noncomputable def internalEdgeEquiv : (componentGraph G F c).edgeSet ≃ internalEdges G F c :=
  Equiv.ofBijective (fun e => ⟨e.val.map Subtype.val,⟨e.val,e.property,rfl⟩⟩)
    ⟨by
      intro e f h
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)),
    by
      rintro ⟨e,a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩⟩

/-- The component vertex's actual component after contracting outside edges. -/
def internalVertex (x : Fiber G F c) : Component G (internalEdges G F c) :=
  componentOf G (internalEdges G F c) x.val

 theorem internalVertex_surjective (hG : G.Connected) :
    Function.Surjective (internalVertex G F c) := by
  have step {x y : V} (hxy : G.Adj x y)
      (hx : ∃ a : Fiber G F c, internalVertex G F c a =
        componentOf G (internalEdges G F c) x) :
      ∃ a : Fiber G F c, internalVertex G F c a =
        componentOf G (internalEdges G F c) y := by
    classical
    by_cases he : s(x,y) ∈ internalEdges G F c
    · exact ⟨⟨y,(internalEdges_endpoints G F c he).2⟩,rfl⟩
    · obtain ⟨a,ha⟩ := hx
      exact ⟨a,ha.trans (SimpleGraph.ConnectedComponent.sound
        ((SimpleGraph.deleteEdges_adj.mpr ⟨hxy,he⟩).reachable))⟩
  intro d
  obtain ⟨v,hv⟩ := d.exists_rep
  obtain ⟨a,ha⟩ := c.exists_rep
  obtain ⟨w⟩ := hG a v
  have walk : ∀ {x y : V}, G.Walk x y →
      (∃ a : Fiber G F c, internalVertex G F c a = componentOf G (internalEdges G F c) x) →
      ∃ a : Fiber G F c, internalVertex G F c a = componentOf G (internalEdges G F c) y := by
    intro x y w
    induction w with
    | nil => exact id
    | cons h w ih => exact fun hx => ih (step h hx)
  obtain ⟨b,hb⟩ := walk w ⟨⟨a,ha⟩,rfl⟩
  exact ⟨b,hb.trans hv⟩

 theorem internalVertex_bijective [Finite V] (hG : G.IsTree) :
    Function.Bijective (internalVertex G F c) := by
  apply (internalVertex_surjective G F c hG.connected).bijective_of_nat_card_le
  have hcard := card_components G (internalEdges G F c) hG (internalEdges_subset G F c)
  have he := Nat.card_congr (internalEdgeEquiv G F c)
  have hc := (SimpleGraph.isTree_iff_connected_and_card.mp
    (componentGraph_isTree G F hG.isAcyclic c)).2
  omega

noncomputable def internalVertexEquiv [Finite V] (hG : G.IsTree) :
    Fiber G F c ≃ Component G (internalEdges G F c) :=
  Equiv.ofBijective _ (internalVertex_bijective G F c hG)

/-- The actual minor-component graph is the quotient obtained by contracting
all original edges outside it. -/
noncomputable def internalQuotientIso [Finite V] (hG : G.IsTree) :
    componentGraph G F c ≃g quotient G (internalEdges G F c) where
  toEquiv := internalVertexEquiv G F c hG
  map_rel_iff' := by
    intro x y
    change (quotient G (internalEdges G F c)).Adj
      (internalVertex G F c x) (internalVertex G F c y) ↔ _
    constructor
    · intro h
      change s(internalVertex G F c x,internalVertex G F c y) ∈ (quotient G (internalEdges G F c)).edgeSet at h
      rw [quotient_edgeSet G (internalEdges G F c) hG.isAcyclic
        (internalEdges_subset G F c)] at h
      obtain ⟨e,⟨a,ha,rfl⟩,he⟩ := h
      have hh : a=s(x,y) := Sym2.map.injective
        (internalVertex_bijective G F c hG).injective (by
          simpa only [Sym2.map_map] using he)
      change s(x,y) ∈ (componentGraph G F c).edgeSet
      rw [← hh]
      exact ha
    · intro h
      exact quotient_adj_of_selected G (internalEdges G F c) hG.isAcyclic
        (internalEdges_subset G F c) ⟨s(x,y),h,rfl⟩

/-- The inherited root is the unique component vertex in the contraction
class of the old root. -/
noncomputable def componentRoot [Finite V] (hG : G.IsTree) (r : V) : Fiber G F c :=
  (internalVertexEquiv G F c hG).symm (componentOf G (internalEdges G F c) r)

 theorem componentRoot_eq [Finite V] (hG : G.IsTree) (r : V) :
    internalVertex G F c (componentRoot G F c hG r)=
      componentOf G (internalEdges G F c) r :=
  (internalVertexEquiv G F c hG).apply_symm_apply _

/-- The old root reaches the inherited root without traversing any edge
internal to the component. This is the intrinsic entry/gate property. -/
theorem root_reachable_without_internal [Finite V] (hG : G.IsTree) (r : V) :
    (G.deleteEdges (internalEdges G F c)).Reachable r
      (componentRoot G F c hG r).val :=
  SimpleGraph.ConnectedComponent.exact (componentRoot_eq G F c hG r).symm

end ExactPath.OrderedPattern
