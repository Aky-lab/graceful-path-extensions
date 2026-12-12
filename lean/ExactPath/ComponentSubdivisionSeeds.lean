import ExactPath.ComponentSubdivisionCut

/-! # The actual nonmajor subdivisions within every component seed -/
namespace ExactPath.ComponentSubdivision
open ComponentQuotient
universe u
variable {V : Type u} (G : SimpleGraph V) (F : Set (Sym2 V))

/-- Include an actual induced-component edge back into the original host. -/
def seedEdge (c : Component G F) (e : (componentGraph G F c).edgeSet) : G.edgeSet :=
  ⟨e.val.map Subtype.val,by
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => exact he⟩

 theorem seedEdge_not_selected (hG : G.IsAcyclic) (c : Component G F)
    (e : (componentGraph G F c).edgeSet) : (seedEdge G F c e).val ∉ F := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y => exact not_selected_of_same_component G F hG he (x.property.trans y.property.symm)

 theorem seedEdge_endpoint_mem (O : Orientation G) (c : Component G F)
    (e : (componentGraph G F c).edgeSet) :
    O.left (seedEdge G F c e) ∈ c.supp ∧ O.right (seedEdge G F c e) ∈ c.supp := by
  have hl : O.left (seedEdge G F c e) ∈ (seedEdge G F c e).val := by
    rw [← O.endpoints]; simp
  have hr : O.right (seedEdge G F c e) ∈ (seedEdge G F c e).val := by
    rw [← O.endpoints]; simp
  obtain ⟨x,_,hx⟩ := Sym2.mem_map.mp hl
  obtain ⟨y,_,hy⟩ := Sym2.mem_map.mp hr
  exact ⟨hx ▸ x.property,hy ▸ y.property⟩

/-- The local orientation is inherited from the exact original edge, so path
positions and endpoint names agree under the inclusion. -/
def seedOrientation (O : Orientation G) (c : Component G F) :
    Orientation (componentGraph G F c) where
  left e := ⟨O.left (seedEdge G F c e),(seedEdge_endpoint_mem G F O c e).1⟩
  right e := ⟨O.right (seedEdge G F c e),(seedEdge_endpoint_mem G F O c e).2⟩
  endpoints e := by
    apply Sym2.map.injective Subtype.val_injective
    exact O.endpoints (seedEdge G F c e)

variable (O : Orientation G) (k : G.edgeSet → ℕ)

abbrev SeedVertex (c : Component G F) :=
  Vertex (componentGraph G F c) (fun e => k (seedEdge G F c e))

/-- An actual component seed has all its old vertices and exactly the interiors
of the original nonmajor edges in that component. -/
def seedGraph (c : Component G F) : SimpleGraph (SeedVertex G F k c) :=
  graph (componentGraph G F c) (seedOrientation G F O c) (fun e => k (seedEdge G F c e))

 theorem seedGraph_isTree [Finite V] (hG : G.IsTree) (c : Component G F) :
    (seedGraph G F O k c).IsTree :=
  isTree _ _ _ (componentGraph_isTree G F hG.isAcyclic c)

namespace Cut
variable {G F}
variable (P : Cut G F) (hG : G.IsAcyclic) (hF : F ⊆ G.edgeSet)

/-- The exact edge partition into nonmajor component edges and named major edges. -/
noncomputable def edgePartition :
    ((Σ c : Component G F,(componentGraph G F c).edgeSet) ⊕ P.Major) ≃ G.edgeSet :=
  (Equiv.sumCongr (Equiv.refl _) (P.majorEquiv.trans (selectedEdgeEquiv G F hG hF))).trans
    (originalEdgeEquiv G F hG hF)

@[simp] theorem edgePartition_seed (c : Component G F) (e : (componentGraph G F c).edgeSet) :
    P.edgePartition hG hF (.inl ⟨c,e⟩) = seedEdge G F c e := rfl

@[simp] theorem edgePartition_major (e : P.Major) :
    P.edgePartition hG hF (.inr e) = P.majorEdge hF e := by
  apply Subtype.ext
  change ((selectedEdgeEquiv G F hG hF).symm
    (selectedEdgeEquiv G F hG hF (P.majorEquiv e))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

include P hG hF in
/-- Every nonmajor original edge belongs to exactly one actual component seed. -/
theorem exists_unique_seed_edge (e : G.edgeSet) (he : e.val ∉ F) :
    ∃! d : Σ c : Component G F,(componentGraph G F c).edgeSet,
      seedEdge G F d.1 d.2 = e := by
  obtain ⟨d,hd⟩ := (P.edgePartition hG hF).surjective e
  cases d with
  | inl d =>
    refine ⟨d,hd,?_⟩
    intro f hf
    have hpart : P.edgePartition hG hF (.inl f) = P.edgePartition hG hF (.inl d) := hf.trans hd.symm
    have hh := (P.edgePartition hG hF).injective hpart
    exact Sum.inl.inj hh
  | inr d =>
    rw [edgePartition_major] at hd
    exact (he (hd ▸ (P.majorEquiv d).property)).elim

end Cut
end ExactPath.ComponentSubdivision
