import ExactPath.TipGapBase

namespace ExactPath.TipGap
open RegularGap

def firstLengths (c : Core) (h : ℕ) : List ℕ :=
  oldLengths c (openRank h) ++ [Nat.dist (openRank h (c 5)) h]

def finalLengths (c : Core) (φ : ℕ → ℕ) (x y : ℕ) : List ℕ :=
  oldLengths c φ ++ [Nat.dist (φ (c 5)) x, Nat.dist x y]

def Sequential (c : Core) (h t : ℕ) : Prop :=
  (firstLengths c h).Nodup ∧
  (finalLengths c (fun v => openRank t (openRank h v)) (openRank t h) t).Nodup
instance (c : Core) (h t : ℕ) : Decidable (Sequential c h t) := by
  unfold Sequential; infer_instance

/-- Open the two final holes, regardless of their relative order. -/
def openTwo (x y v : ℕ) : ℕ := openRank (max x y) (openRank (min x y) v)

def Joint (c : Core) (x y : ℕ) : Prop :=
  (finalLengths c (openTwo x y) x y).Nodup
instance (c : Core) (x y : ℕ) : Decidable (Joint c x y) := by
  unfold Joint; infer_instance

def oneEdge (i : Fin 10) : Sym2 (Fin 11) :=
  ![s(0,1), s(1,2), s(1,3), s(2,4), s(3,5),
    s(0,6), s(0,7), s(0,8), s(0,9), s(5,10)] i

def twoEdge (i : Fin 11) : Sym2 (Fin 12) :=
  ![s(0,1), s(1,2), s(1,3), s(2,4), s(3,5),
    s(0,6), s(0,7), s(0,8), s(0,9), s(5,10), s(10,11)] i

def oneGraph : SimpleGraph (Fin 11) := SimpleGraph.fromEdgeSet (Set.range oneEdge)
def twoGraph : SimpleGraph (Fin 12) := SimpleGraph.fromEdgeSet (Set.range twoEdge)

theorem oneEdge_injective : Function.Injective oneEdge := by decide
theorem twoEdge_injective : Function.Injective twoEdge := by decide

theorem oneEdge_mem (i : Fin 10) : oneEdge i ∈ oneGraph.edgeSet := by
  rw [oneGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨i, rfl⟩, by fin_cases i <;> decide⟩
theorem twoEdge_mem (i : Fin 11) : twoEdge i ∈ twoGraph.edgeSet := by
  rw [twoGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨i, rfl⟩, by fin_cases i <;> decide⟩

def oneRank (f : Fin 10 → Fin 10) (h : ℕ) (v : Fin 11) : ℕ :=
  if hv : v.val < 10 then openRank h (f ⟨v.val, hv⟩) else h

def finalRank (f : Fin 10 → Fin 10) (φ : ℕ → ℕ) (x y : ℕ) (v : Fin 12) : ℕ :=
  if hv : v.val < 10 then φ (f ⟨v.val, hv⟩) else if v.val = 10 then x else y

theorem firstLengths_perm (f : Fin 10 ≃ Fin 10) (h : ℕ) :
    (firstLengths (coreOf f) h).Perm
      (List.ofFn (fun i => edgeLength (oneRank f h) (oneEdge i))) := by
  have hh := (oldLengths_perm f (openRank h)).append_right
    [Nat.dist (openRank h (f 5)) h]
  simpa [firstLengths, oneEdge, oneRank, coreOf, List.ofFn_succ] using hh

theorem finalLengths_perm (f : Fin 10 ≃ Fin 10) (φ : ℕ → ℕ) (x y : ℕ) :
    (finalLengths (coreOf f) φ x y).Perm
      (List.ofFn (fun i => edgeLength (finalRank f φ x y) (twoEdge i))) := by
  have hh := (oldLengths_perm f φ).append_right
    [Nat.dist (φ (f 5)) x, Nat.dist x y]
  simpa [finalLengths, twoEdge, finalRank, coreOf, List.ofFn_succ] using hh

theorem graceful_inventory {V : Type*} {G : SimpleGraph V} {n m : ℕ}
    (f : GracefulLabeling G n) (e : Fin m → G.edgeSet) (he : Function.Injective e) :
    (List.ofFn (fun i => edgeLength (fun v => (f.label v).val) (e i).val)).Nodup := by
  rw [List.nodup_ofFn]
  intro i j hij
  apply he
  apply f.colors.injective
  apply Fin.ext
  have h1 := f.edge_length (e i)
  have h2 := f.edge_length (e j)
  dsimp only at hij
  omega

theorem first_nodup_of_graceful (f : Fin 10 ≃ Fin 10) (h : ℕ)
    (F : GracefulLabeling oneGraph 10)
    (layout : ∀ v, (F.label v).val = oneRank f h v) :
    (firstLengths (coreOf f) h).Nodup := by
  apply (firstLengths_perm f h).nodup_iff.mpr
  have hn := graceful_inventory F (fun i => ⟨oneEdge i, oneEdge_mem i⟩)
    (fun _ _ h => oneEdge_injective (congrArg Subtype.val h))
  simpa only [layout] using hn

theorem final_nodup_of_graceful (f : Fin 10 ≃ Fin 10) (φ : ℕ → ℕ) (x y : ℕ)
    (F : GracefulLabeling twoGraph 11)
    (layout : ∀ v, (F.label v).val = finalRank f φ x y v) :
    (finalLengths (coreOf f) φ x y).Nodup := by
  apply (finalLengths_perm f φ x y).nodup_iff.mpr
  have hn := graceful_inventory F (fun i => ⟨twoEdge i, twoEdge_mem i⟩)
    (fun _ _ h => twoEdge_injective (congrArg Subtype.val h))
  simpa only [layout] using hn

end ExactPath.TipGap
