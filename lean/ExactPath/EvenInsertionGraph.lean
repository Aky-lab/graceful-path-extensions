import ExactPath.BlockJoinGraph
import ExactPath.PathOrdersGraph

namespace ExactPath
namespace Pendant
universe u v
variable {V : Type u} {ι : Type v}

/-- A request retains its identity and each of its path positions. -/
abbrev Vertices (V : Type u) (ι : Type v) (M : ℕ) := V ⊕ (ι × Fin M)

/-- Original edges, within-request path edges, and the prescribed root attachments. -/
def graph (G : SimpleGraph V) (parent : ι → V) (M : ℕ) :
    SimpleGraph (Vertices V ι M) where
  Adj x y := match x, y with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr (i,j) => x=parent i ∧ j.val=0
    | .inr (i,j), .inl y => y=parent i ∧ j.val=0
    | .inr (i,j), .inr (i',j') => i=i' ∧ (SimpleGraph.pathGraph M).Adj j j'
  symm := by
    intro x y h
    cases x with
    | inl x => cases y <;> dsimp at *; exact G.symm h; exact h
    | inr x =>
      cases y with
      | inl y => exact h
      | inr y => exact ⟨h.1.symm, SimpleGraph.Adj.symm h.2⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl x => exact fun h => h.ne rfl
    | inr x => exact fun h => h.2.ne rfl⟩

abbrev PartialVertices (V : Type u) {ι : Type v} (M : ℕ) (done : List ι) :=
  Vertices V {i // i∈done} M

/-- The partial graph on exactly the completed request identifiers. -/
def partialGraph (G : SimpleGraph V) (parent : ι → V) (M : ℕ) (done : List ι) :
    SimpleGraph (PartialVertices V M done) := graph G (fun i => parent i.val) M

/-- The chronological insertion map, preserving every existing vertex tag. -/
def insertMap (M : ℕ) (done : List ι) (i : ι) :
    Fin M ⊕ PartialVertices V M done → PartialVertices V M (i::done)
  | .inl j => .inr (⟨i, by simp⟩,j)
  | .inr (.inl x) => .inl x
  | .inr (.inr (a,j)) => .inr (⟨a.val, by simp [a.property]⟩,j)

theorem insertMap_bijective (M : ℕ) (done : List ι) (i : ι) (hi : i∉done) :
    Function.Bijective (insertMap (V:=V) M done i) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => simpa [insertMap] using h
      | inr y =>
        cases y with
        | inl y => simp [insertMap] at h
        | inr y =>
          have he : i=y.1.val := by simpa [insertMap] using congrArg (fun z => match z with | .inl _ => i | .inr a => a.1.val) h
          exact (hi (he ▸ y.1.property)).elim
    | inr x =>
      cases y with
      | inl y =>
        cases x with
        | inl x => simp [insertMap] at h
        | inr x =>
          have he : x.1.val=i := by simpa [insertMap] using congrArg (fun z => match z with | .inl _ => i | .inr a => a.1.val) h
          exact (hi (he ▸ x.1.property)).elim
      | inr y =>
        cases x <;> cases y <;> simp only [insertMap, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h ⊢
        · exact h
        · contradiction
        · contradiction
        · exact Prod.ext (Subtype.ext h.1) h.2
  · intro x
    cases x with
    | inl x => exact ⟨.inr (.inl x), rfl⟩
    | inr x =>
      rcases x with ⟨⟨a,ha⟩,j⟩
      rcases List.mem_cons.mp ha with he | he
      · subst a; exact ⟨.inl j, rfl⟩
      · exact ⟨.inr (.inr (⟨a,he⟩,j)), rfl⟩

noncomputable def insertEquiv (M : ℕ) (done : List ι) (i : ι) (hi : i∉done) :
    (Fin M ⊕ PartialVertices V M done) ≃ PartialVertices V M (i::done) :=
  Equiv.ofBijective (insertMap M done i) (insertMap_bijective M done i hi)

/-- A fresh request is exactly one bridge insertion, with no additional edges. -/
noncomputable def insertIso (G : SimpleGraph V) (parent : ι → V) (M : ℕ)
    (hM : 0<M) (done : List ι) (i : ι) (hi : i∉done) :
    bridgeGraph (SimpleGraph.pathGraph M) (partialGraph G parent M done)
      (pathFirst hM) (.inl (parent i)) ≃g partialGraph G parent M (i::done) where
  toEquiv := insertEquiv M done i hi
  map_rel_iff' := by
    intro x y
    change (partialGraph G parent M (i::done)).Adj (insertMap M done i x) (insertMap M done i y) ↔ _
    cases x with
    | inl x =>
      cases y with
      | inl y => simp [insertMap, partialGraph, graph]
      | inr y =>
        cases y with
        | inl y => simp [insertMap, partialGraph, graph, pathFirst, Fin.ext_iff, and_comm]
        | inr y =>
          have hn : i≠y.1.val := fun he => hi (he ▸ y.1.property)
          simp [insertMap, partialGraph, graph, hn]
    | inr x =>
      cases y with
      | inl y =>
        cases x with
        | inl x => simp [insertMap, partialGraph, graph, pathFirst, Fin.ext_iff, and_comm]
        | inr x =>
          have hn : x.1.val≠i := fun he => hi (he ▸ x.1.property)
          simp [insertMap, partialGraph, graph, hn]
      | inr y =>
        cases x <;> cases y <;> simp [insertMap, partialGraph, graph, Subtype.ext_iff]

@[simp] theorem insertIso_original (G : SimpleGraph V) (parent : ι → V) (M : ℕ)
    (hM : 0<M) (done : List ι) (i : ι) (hi : i∉done) (x : V) :
    insertIso G parent M hM done i hi (.inr (.inl x)) = .inl x := rfl

@[simp] theorem insertIso_new (G : SimpleGraph V) (parent : ι → V) (M : ℕ)
    (hM : 0<M) (done : List ι) (i : ι) (hi : i∉done) (j : Fin M) :
    insertIso G parent M hM done i hi (.inl j) = .inr (⟨i, by simp⟩,j) := rfl

@[simp] theorem insertIso_existing (G : SimpleGraph V) (parent : ι → V) (M : ℕ)
    (hM : 0<M) (done : List ι) (i : ι) (hi : i∉done)
    (a : {a // a∈done}) (j : Fin M) :
    insertIso G parent M hM done i hi (.inr (.inr (a,j))) =
      .inr (⟨a.val, by simp [a.property]⟩,j) := rfl

/-- The empty chronological construction is exactly the original graph. -/
def emptyIso (G : SimpleGraph V) (parent : ι → V) (M : ℕ) :
    G ≃g partialGraph G parent M [] where
  toEquiv :=
    { toFun := Sum.inl
      invFun := fun x => match x with
        | .inl x => x
        | .inr (a,_) => False.elim (by simpa using a.property)
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        cases x with
        | inl x => rfl
        | inr x => exact False.elim (by simpa using x.1.property) }
  map_rel_iff' := by intro x y; rfl

@[simp] theorem emptyIso_apply (G : SimpleGraph V) (parent : ι → V) (M : ℕ) (x : V) :
    emptyIso G parent M x = .inl x := rfl

/-- Once every request is present, erase membership proofs and retain the original IDs. -/
noncomputable def completeEquiv (M : ℕ) (done : List ι) (hall : ∀ i, i∈done) :
    PartialVertices V M done ≃ Vertices V ι M :=
  Equiv.sumCongr (Equiv.refl V) (Equiv.prodCongr
    { toFun := Subtype.val
      invFun := fun i => ⟨i, hall i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (Equiv.refl (Fin M)))

/-- The completed chronological construction is the canonical requested pendant graph. -/
noncomputable def completeIso (G : SimpleGraph V) (parent : ι → V) (M : ℕ)
    (done : List ι) (hall : ∀ i, i∈done) :
    partialGraph G parent M done ≃g graph G parent M where
  toEquiv := completeEquiv M done hall
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [completeEquiv, partialGraph, graph, Subtype.ext_iff]

@[simp] theorem completeIso_original (G : SimpleGraph V) (parent : ι → V) (M : ℕ)
    (done : List ι) (hall : ∀ i, i∈done) (x : V) :
    completeIso G parent M done hall (.inl x) = .inl x := rfl

@[simp] theorem completeIso_request (G : SimpleGraph V) (parent : ι → V) (M : ℕ)
    (done : List ι) (hall : ∀ i, i∈done) (i : {i // i∈done}) (j : Fin M) :
    completeIso G parent M done hall (.inr (i,j)) = .inr (i.val,j) := rfl

end Pendant
end ExactPath
