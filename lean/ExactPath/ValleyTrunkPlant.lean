import ExactPath.ValleyTrunkAppend

namespace ExactPath.ValleyPattern
universe u
variable {A : Type u}

def plantSide (side : A → ℕ) (d : ℕ) : Option A → ℕ
  | none => d
  | some a => side a

def plantSite (site : A → ℕ) (total : ℕ) : Option A → ℕ
  | none => total+1
  | some a => site a

/-- The new junction is the zero vertex of the newly planted path. All
remaining vertices are the new arm, without duplicating the junction. -/
def plantSpineMap (total : ℕ) (side : A → ℕ) (d : ℕ) :
    (FlatSpineVertex total A side ⊕ Fin (d+1)) →
      FlatSpineVertex (total+1) (Option A) (plantSide side d)
  | .inl (.inl i) => .inl ⟨i.val,by have := i.isLt; omega⟩
  | .inl (.inr a) => .inr ⟨some a.1,a.2⟩
  | .inr j => if h : j.val=0 then .inl ⟨total+1,by omega⟩
      else .inr ⟨none,⟨j.val-1,by have := j.isLt; dsimp [plantSide]; omega⟩⟩

def plantSpineInverse (total : ℕ) (side : A → ℕ) (d : ℕ) :
    FlatSpineVertex (total+1) (Option A) (plantSide side d) →
      (FlatSpineVertex total A side ⊕ Fin (d+1))
  | .inl i => if h : i.val < total+1 then .inl (.inl ⟨i.val,h⟩)
      else .inr ⟨0,by omega⟩
  | .inr ⟨none,j⟩ => .inr ⟨j.val+1,by have := j.isLt; dsimp [plantSide] at this; omega⟩
  | .inr ⟨some a,j⟩ => .inl (.inr ⟨a,j⟩)

noncomputable def plantSpineEquiv (total : ℕ) (side : A → ℕ) (d : ℕ) :
    (FlatSpineVertex total A side ⊕ Fin (d+1)) ≃
      FlatSpineVertex (total+1) (Option A) (plantSide side d) where
  toFun := plantSpineMap total side d
  invFun := plantSpineInverse total side d
  left_inv := by
    intro x
    rcases x with (i|a)|j
    · simp [plantSpineMap,plantSpineInverse,i.isLt]
    · rfl
    · by_cases hj : j.val=0
      · simp only [plantSpineMap,dif_pos hj,plantSpineInverse,lt_self_iff_false,dif_neg]
        apply congrArg Sum.inr
        exact Fin.ext hj.symm
      · simp only [plantSpineMap,dif_neg hj,plantSpineInverse]
        apply congrArg Sum.inr
        apply Fin.ext
        dsimp
        omega
  right_inv := by
    intro x
    rcases x with i|⟨a,j⟩
    · by_cases hi : i.val < total+1
      · simp only [plantSpineInverse,dif_pos hi,plantSpineMap]
      · have he : i.val=total+1 := by have := i.isLt; omega
        simp only [plantSpineInverse,dif_neg hi,plantSpineMap,dif_pos rfl]
        apply congrArg Sum.inl
        exact Fin.ext he.symm
    · cases a with
      | none =>
        simp [plantSpineInverse,plantSpineMap]
      | some a => rfl

/-- Planting a side path creates one new junction and exactly `d` pendant
vertices. Its original zero vertex is the new rightmost spine vertex. -/
noncomputable def plantSpineIso (total : ℕ) (site side : A → ℕ)
    (hsite : ∀ a, site a ≤ total) (d : ℕ) :
    bridgeGraph (flatSpineGraph total A site side) (SimpleGraph.pathGraph (d+1))
      (.inl ⟨total,by omega⟩) (pathFirst (by omega)) ≃g
      flatSpineGraph (total+1) (Option A) (plantSite site total) (plantSide side d) where
  toEquiv := plantSpineEquiv total side d
  map_rel_iff' := by
    intro x y
    change (flatSpineGraph _ _ _ _).Adj (plantSpineMap total side d x)
      (plantSpineMap total side d y) ↔ _
    rcases x with (i|a)|j <;> rcases y with (i'|a')|j' <;>
      simp only [plantSpineMap]
    all_goals try split_ifs
    all_goals simp only [flatSpineGraph,plantSite,plantSide,
      bridgeGraph_adj_inl,bridgeGraph_adj_inr,bridgeGraph_adj_cross,
      bridgeGraph_adj_cross',SimpleGraph.pathGraph_adj,Sum.inl.injEq,
      Sum.inr_ne_inl, false_and,Fin.ext_iff,pathFirst,
      Option.some.injEq,Option.some_ne_none, reduceCtorEq, true_and, and_false]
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
