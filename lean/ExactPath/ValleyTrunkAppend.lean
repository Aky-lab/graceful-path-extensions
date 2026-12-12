import ExactPath.ValleyTrunkFlatGraph

namespace ExactPath.ValleyPattern
universe u
variable {A : Type u} (total : ℕ) (site side : A → ℕ)

/-- Coordinates after appending an actual path beyond the current spine tip. -/
def appendSpineMap (k : ℕ) :
    (FlatSpineVertex total A side ⊕ Fin k) → FlatSpineVertex (total+k) A side
  | .inl (.inl i) => .inl ⟨i.val,by have := i.isLt; omega⟩
  | .inl (.inr a) => .inr a
  | .inr j => .inl ⟨total+1+j.val,by have := j.isLt; omega⟩

theorem appendSpineMap_bijective (k : ℕ) :
    Function.Bijective (appendSpineMap total side k) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases x with
      | inl i =>
        cases y with
        | inl y =>
          cases y with
          | inl j =>
            have hv := congrArg Fin.val (Sum.inl.inj h)
            exact congrArg (fun i : Fin (total+1) => Sum.inl (Sum.inl i)) (Fin.ext hv)
          | inr a => cases h
        | inr j =>
          have hv := congrArg Fin.val (Sum.inl.inj h)
          have := i.isLt
          dsimp [appendSpineMap] at hv
          omega
      | inr a =>
        cases y with
        | inl y =>
          cases y with
          | inl i => cases h
          | inr b => exact congrArg (fun a => Sum.inl (Sum.inr a)) (Sum.inr.inj h)
        | inr j => cases h
    | inr i =>
      cases y with
      | inl y =>
        cases y with
        | inl j =>
          have hv := congrArg Fin.val (Sum.inl.inj h)
          have := j.isLt
          dsimp [appendSpineMap] at hv
          omega
        | inr a => cases h
      | inr j =>
        have hv := congrArg Fin.val (Sum.inl.inj h)
        dsimp [appendSpineMap] at hv
        exact congrArg Sum.inr (Fin.ext (by omega))
  · intro x
    cases x with
    | inl i =>
      by_cases h : i.val < total+1
      · exact ⟨.inl (.inl ⟨i.val,h⟩), rfl⟩
      · refine ⟨.inr ⟨i.val-(total+1),by have := i.isLt; omega⟩,?_⟩
        apply congrArg Sum.inl
        apply Fin.ext
        dsimp [appendSpineMap]
        omega
    | inr a => exact ⟨.inl (.inr a),rfl⟩

/-- Appending a path at the actual right spine endpoint adds exactly its
vertices and edges, while retaining every old arm at the same coordinate. -/
noncomputable def appendSpineIso (hsite : ∀ a, site a ≤ total)
    (k : ℕ) (hk : 0 < k) :
    bridgeGraph (flatSpineGraph total A site side) (SimpleGraph.pathGraph k)
      (.inl ⟨total,by omega⟩) (pathFirst hk) ≃g
      flatSpineGraph (total+k) A site side where
  toEquiv := Equiv.ofBijective (appendSpineMap total side k)
    (appendSpineMap_bijective total side k)
  map_rel_iff' := by
    intro x y
    rcases x with (i|a)|j <;> rcases y with (i'|a')|j' <;>
      simp only [Equiv.ofBijective_apply, appendSpineMap, flatSpineGraph,
        bridgeGraph_adj_inl, bridgeGraph_adj_inr, bridgeGraph_adj_cross,
        bridgeGraph_adj_cross', SimpleGraph.pathGraph_adj, Sum.inl.injEq,
        Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, false_and,
        Fin.ext_iff, pathFirst]
    all_goals try rfl
    all_goals try omega
    · rw [iff_false]
      rintro ⟨he,_⟩
      have hb := hsite a.1
      omega
    · rw [iff_false]
      rintro ⟨he,_⟩
      have hb := hsite a'.1
      omega

end ExactPath.ValleyPattern
