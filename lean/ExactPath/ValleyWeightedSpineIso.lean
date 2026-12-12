import ExactPath.ValleyWeightedSpineAdjacency

namespace ExactPath.ValleyPattern.WeightedSpine
open scoped BigOperators
variable {n : ℕ} {A : Type} (attach : A → Fin (n+1))
variable (L : Fin n → ℕ) (S : A → ℕ) (hL : ∀i,0<L i) (hS : ∀a,0<S a)

/-- Separate the unique spine root and its path packets from pendant fibers. -/
def separateVertex : (packets n A attach L S hL hS).Vertex ≃
    SpineVertex L ⊕ (Σa,Fin (S a)) where
  toFun
    | none => .inl none
    | some ⟨.inl i,j⟩ => .inl (some ⟨i,j⟩)
    | some ⟨.inr a,j⟩ => .inr ⟨a,j⟩
  invFun
    | .inl x => embedSpine attach L S hL hS x
    | .inr ⟨a,j⟩ => embedArm attach L S hL hS a j
  left_inv := by
    intro x
    cases x with
    | none => rfl
    | some x => rcases x with ⟨e,j⟩; cases e <;> rfl
  right_inv := by
    intro x
    cases x with
    | inl x => cases x <;> rfl
    | inr x => rcases x with ⟨a,j⟩; rfl

noncomputable def vertexEquiv : (packets n A attach L S hL hS).Vertex ≃
    FlatSpineVertex (∑i,L i) A S :=
  (separateVertex attach L S hL hS).trans
    (Equiv.sumCongr (spineEquiv L) (Equiv.refl _))

@[simp] theorem vertexEquiv_spine (x : SpineVertex L) :
    vertexEquiv attach L S hL hS (embedSpine attach L S hL hS x)=.inl (spineEquiv L x) := by
  cases x <;> rfl

@[simp] theorem vertexEquiv_arm (a : A) (j : Fin (S a)) :
    vertexEquiv attach L S hL hS (embedArm attach L S hL hS a j)=.inr ⟨a,j⟩ := rfl

/-- The exact subdivision graph, with no extra vertices or padding, in flat
weighted spine coordinates. All physical path lengths are retained. -/
noncomputable def flatIso : (packets n A attach L S hL hS).graph ≃g
    flatSpineGraph (∑i,L i) A (fun a=>prefixAt L (attach a)) S where
  toEquiv := vertexEquiv attach L S hL hS
  map_rel_iff' := by
    intro x y
    obtain ⟨x,rfl⟩ := (separateVertex attach L S hL hS).symm.surjective x
    obtain ⟨y,rfl⟩ := (separateVertex attach L S hL hS).symm.surjective y
    cases x with
    | inl x => cases y with
      | inl y =>
        change (flatSpineGraph _ A _ S).Adj
          (vertexEquiv attach L S hL hS (embedSpine attach L S hL hS x))
          (vertexEquiv attach L S hL hS (embedSpine attach L S hL hS y)) ↔ _
        rw [vertexEquiv_spine,vertexEquiv_spine]
        exact (spine_adjacency attach L S hL hS x y).symm
      | inr y =>
        rcases y with ⟨a,j⟩
        change (flatSpineGraph _ A _ S).Adj
          (vertexEquiv attach L S hL hS (embedSpine attach L S hL hS x))
          (vertexEquiv attach L S hL hS (embedArm attach L S hL hS a j)) ↔ _
        rw [vertexEquiv_spine,vertexEquiv_arm]
        exact (spine_arm_adjacency attach L S hL hS x a j).symm
    | inr x =>
      rcases x with ⟨a,i⟩
      cases y with
      | inl y =>
        change (flatSpineGraph _ A _ S).Adj
          (vertexEquiv attach L S hL hS (embedArm attach L S hL hS a i))
          (vertexEquiv attach L S hL hS (embedSpine attach L S hL hS y)) ↔ _
        rw [SimpleGraph.adj_comm]
        conv_rhs => rw [SimpleGraph.adj_comm]
        rw [vertexEquiv_spine,vertexEquiv_arm]
        exact (spine_arm_adjacency attach L S hL hS y a i).symm
      | inr y =>
        rcases y with ⟨b,j⟩
        change (flatSpineGraph _ A _ S).Adj
          (vertexEquiv attach L S hL hS (embedArm attach L S hL hS a i))
          (vertexEquiv attach L S hL hS (embedArm attach L S hL hS b j)) ↔ _
        rw [vertexEquiv_arm,vertexEquiv_arm]
        exact (arm_adjacency attach L S hL hS a b i j).symm

end ExactPath.ValleyPattern.WeightedSpine
