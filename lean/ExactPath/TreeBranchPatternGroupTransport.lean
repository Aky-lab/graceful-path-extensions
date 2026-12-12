import ExactPath.TreeBranchPatternCentralChoice

/-! # Exact transport of packet group names and their parent links -/
noncomputable section
namespace ExactPath.PacketContraction.Skeleton

/-- Renaming group indices leaves every packet coordinate unchanged. -/
def groupIso (S T : Skeleton) (e : T.Group ≃ S.Group)
    (hp : ∀ i, S.parent (e i)=(T.parent i).map (fun p=>(e p.1,p.2)))
    (n : S.Group → ℕ) : T.graph (n ∘ e) ≃g S.graph n where
  toEquiv := Equiv.sigmaCongrLeft (β := fun i=>Fin (n i)) e
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change ((e i=e j ∧ (x.val+1=y.val ∨ y.val+1=x.val)) ∨
      (∃ b,S.parent (e j)=some (e i,b) ∧ atEnd x b ∧ y.val=0) ∨
      (∃ b,S.parent (e i)=some (e j,b) ∧ atEnd y b ∧ x.val=0)) ↔ _
    rw [hp i,hp j]
    cases hi : T.parent i <;> cases hj : T.parent j <;>
      simp [graph,hi,hj,Option.map,e.injective.eq_iff,Prod.ext_iff]

end ExactPath.PacketContraction.Skeleton

namespace ExactPath.TreeBranchPattern
attribute [local instance] Classical.propDecidable
open OrderedBranchPacketData PacketContraction
variable {V : Type} {G : SimpleGraph V} {a b : V}

 theorem rooted_parent_of_adj (R : RootedEdgeEncoding G a) (hab : G.Adj a b) :
    R.parent b=a := by
  rcases (R.adj_iff a b).mp hab with h|h
  · exact (h.1 rfl).elim
  · exact h.2

/-- Every actual nonroot source vertex has one central, left, or right name. -/
def centralGroupName (R : RootedEdgeEncoding G a) (hab : G.Adj a b) :
    Option (LeftOuter R hab ⊕ RightOuter R hab) → {v : V // v≠a}
  | none => ⟨b,hab.ne.symm⟩
  | some (Sum.inl e) => e.val
  | some (Sum.inr e) => e.val

 theorem centralGroupName_injective (R : RootedEdgeEncoding G a) (hab : G.Adj a b) :
    Function.Injective (centralGroupName R hab) := by
  have hpb := rooted_parent_of_adj R hab
  have hlr (e : LeftOuter R hab) (f : RightOuter R hab) : e.val≠f.val := by
    intro h
    have hh := congrArg (fun x : {v : V // v≠a}=>R.parent x.val) h
    change R.parent e.val.val=R.parent f.val.val at hh
    rw [e.property.2,f.property] at hh
    exact hab.ne hh
  have hcr (f : RightOuter R hab) : (⟨b,hab.ne.symm⟩ : {v : V // v≠a})≠f.val := by
    intro h
    have hh := congrArg (fun x : {v : V // v≠a}=>R.parent x.val) h
    change R.parent b=R.parent f.val.val at hh
    rw [hpb,f.property] at hh
    exact hab.ne hh
  rintro (_ | e) (_ | f) h
  · rfl
  · cases f with
    | inl e => exact (e.property.1 h.symm).elim
    | inr e => exact (hcr e h).elim
  · cases e with
    | inl e => exact (e.property.1 h).elim
    | inr e => exact (hcr e h.symm).elim
  · cases e with
    | inl e =>
      cases f with
      | inl f => exact congrArg (fun x : LeftOuter R hab=>some (Sum.inl x)) (Subtype.ext h)
      | inr f => exact (hlr e f h).elim
    | inr e =>
      cases f with
      | inl f => exact (hlr f e h.symm).elim
      | inr f => exact congrArg (fun x : RightOuter R hab=>some (Sum.inr x)) (Subtype.ext h)

 theorem centralGroupName_surjective (R : RootedEdgeEncoding G a) (hab : G.Adj a b)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) : Function.Surjective (centralGroupName R hab) := by
  intro e
  by_cases he : e=⟨b,hab.ne.symm⟩
  · exact ⟨none,he.symm⟩
  · rcases rooted_two_junction_parent_shape R hab (fun _=>1) (fun _=>Nat.zero_lt_one)
      hleaf e with h|h
    · exact ⟨some (Sum.inl ⟨e,he,(rooted_parent_none_iff R _ _ e).mp h⟩),rfl⟩
    · exact ⟨some (Sum.inr ⟨e,(rooted_parent_some_iff R _ _ e _).mp h⟩),rfl⟩

/-- This equivalence names literal source vertices, with no classification provider. -/
def centralGroupNamesEquiv (R : RootedEdgeEncoding G a) (hab : G.Adj a b)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) :
    Option (LeftOuter R hab ⊕ RightOuter R hab) ≃ {v : V // v≠a} :=
  Equiv.ofBijective (centralGroupName R hab)
    ⟨centralGroupName_injective R hab,centralGroupName_surjective R hab hleaf⟩

/-- Degree three/four fixes the two outer index sets to `Fin 2` and `Fin 3`. -/
def threeFourGroupEquiv [Fintype V] [DecidableRel G.Adj]
    (R : RootedEdgeEncoding G a) (hab : G.Adj a b)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) (ha : G.degree a=3) (hb : G.degree b=4) :
    Option (Fin 2 ⊕ Fin 3) ≃ {v : V // v≠a} :=
  (Equiv.optionCongr (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (leftOuter_card R hab ha)).symm
    (Fintype.equivFinOfCardEq (rightOuter_card R hab hb)).symm)).trans
    (centralGroupNamesEquiv R hab hleaf)

@[simp] theorem threeFourGroupEquiv_none [Fintype V] [DecidableRel G.Adj]
    (R : RootedEdgeEncoding G a) (hab : G.Adj a b)
    (hleaf : ∀ v,v≠a → v≠b → IsLeaf G v) (ha : G.degree a=3) (hb : G.degree b=4) :
    threeFourGroupEquiv R hab hleaf ha hb none=⟨b,hab.ne.symm⟩ := rfl

end ExactPath.TreeBranchPattern
