import ExactPath.OrderedBranchRelabel

namespace ExactPath
namespace OrderedBranchPacketData

/-- A partially enumerated set of actual source edges, closed under parents.
All fields concern only names, physical lengths, and ordinary incidence. -/
structure SourceEmbedding (D F : OrderedBranchPacketData) where
  edge : D.E ↪ F.E
  length_eq : ∀ e, D.length e = F.length (edge e)
  parent_eq : ∀ e, (D.parent e).map edge = F.parent (edge e)

namespace SourceEmbedding

variable {D F : OrderedBranchPacketData}

/-- Adding the next fresh source edge extends its partial enumeration. -/
def attach (A : SourceEmbedding D F) (p : Option D.E) (e : F.E)
    (fresh : e ∉ Set.range A.edge)
    (parent : F.parent e = p.map A.edge) :
    SourceEmbedding (D.attach p (F.length e) (F.positive e)) F where
  edge :=
    { toFun := Sum.elim A.edge (fun _ => e)
      inj' := by
        intro x y h
        cases x with
        | inl x => cases y with
          | inl y => exact congrArg Sum.inl (A.edge.injective h)
          | inr y => exact False.elim (fresh ⟨x,h⟩)
        | inr x => cases y with
          | inl y => exact False.elim (fresh ⟨y,h.symm⟩)
          | inr y => exact congrArg Sum.inr (Subsingleton.elim _ _) }
  length_eq x := by
    cases x with
    | inl x => exact A.length_eq x
    | inr x => rfl
  parent_eq x := by
    cases x with
    | inl x =>
      change ((D.parent x).map Sum.inl).map (Sum.elim A.edge (fun _ => e)) = _
      simpa [Option.map_map] using A.parent_eq x
    | inr x =>
      change (p.map Sum.inl).map (Sum.elim A.edge (fun _ => e)) = _
      simpa [Option.map_map] using parent.symm

/-- Once every source edge has appeared, the naming equivalence and hence
its graph isomorphism are constructed automatically. -/
noncomputable def naming (A : SourceEmbedding D F) (onto : Function.Surjective A.edge) :
    Naming D F where
  edge := Equiv.ofBijective A.edge ⟨A.edge.injective,onto⟩
  length_eq := A.length_eq
  parent_eq := A.parent_eq

/-- Initialize the construction at the distinguished source edge. -/
def central (F : OrderedBranchPacketData) (e : F.E) (hp : F.parent e=none) :
    SourceEmbedding (.single (F.length e) (F.positive e)) F where
  edge :=
    { toFun := fun _ => e
      inj' := fun x y _ => @Subsingleton.elim (Fin 1) inferInstance x y }
  length_eq := fun _ => rfl
  parent_eq := fun _ => hp.symm

end SourceEmbedding
end OrderedBranchPacketData
end ExactPath
