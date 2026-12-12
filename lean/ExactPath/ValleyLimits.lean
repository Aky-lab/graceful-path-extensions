import ExactPath.ValleySubsequences
import Mathlib.Topology.Order.OrderClosed

/-! The real valley condition is closed under fixed-coordinate limits; no
choice of a common turning position is assumed. -/
namespace ExactPath
open Filter

 theorem RealValleyList.iff_cut (l : List ℝ) : RealValleyList l ↔
    ∃ i≤l.length,(l.take i).Pairwise (·≥·) ∧ (l.drop i).Pairwise (·≤·) := by
  constructor
  · intro hv
    cases l with
    | nil => exact ⟨0,by simp,by simp,by simp⟩
    | cons h hs =>
      obtain ⟨a,b,he,ha,hb⟩ := hv.split_descending_rising
      refine ⟨a.length,?_,?_,?_⟩ <;> rw [he]
      · simp
      · simpa using ha
      · simpa using hb
  · rintro ⟨i,_,ha,hb⟩
    have h := RealValleyList.of_split (l.take i) (l.drop i) ha hb
    simpa only [List.take_append_drop] using h

 theorem isClosed_pairwise_coordinates {I : Type*} (l : List I) (reverse : Bool) :
    IsClosed {f : I → ℝ | l.Pairwise (fun i j=>if reverse then f j≤f i else f i≤f j)} := by
  induction l with
  | nil => simpa using (isClosed_univ : IsClosed (Set.univ : Set (I → ℝ)))
  | cons i l ih =>
    have he : {f : I → ℝ | (i::l).Pairwise
          (fun i j=>if reverse then f j≤f i else f i≤f j)} =
        {f | ∀ j∈l,if reverse then f j≤f i else f i≤f j} ∩
        {f | l.Pairwise (fun i j=>if reverse then f j≤f i else f i≤f j)} := by
      ext f
      simp only [Set.mem_setOf_eq,Set.mem_inter_iff,List.pairwise_cons]
    rw [he]
    apply IsClosed.inter _ ih
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    cases reverse with
    | false => exact isClosed_le (continuous_apply i) (continuous_apply j)
    | true => exact isClosed_le (continuous_apply j) (continuous_apply i)

 theorem isClosed_valley_coordinates {I : Type*} (l : List I) :
    IsClosed {f : I → ℝ | RealValleyList (l.map f)} := by
  classical
  have he : {f : I → ℝ | RealValleyList (l.map f)} =
      ⋃ i : Fin (l.length+1),
        {f | (l.take i.val).Pairwise (fun x y=>f y≤f x)} ∩
        {f | (l.drop i.val).Pairwise (fun x y=>f x≤f y)} := by
    ext f
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,RealValleyList.iff_cut,
      List.length_map,←List.map_take,←List.map_drop,List.pairwise_map]
    constructor
    · rintro ⟨i,hi,h₁,h₂⟩
      exact ⟨⟨i,by omega⟩,h₁,h₂⟩
    · rintro ⟨i,h₁,h₂⟩
      exact ⟨i.val,by have := i.isLt; omega,h₁,h₂⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  intro i
  exact (isClosed_pairwise_coordinates (l.take i.val) true).inter
    (isClosed_pairwise_coordinates (l.drop i.val) false)

 theorem RealValleyList.of_tendsto {I : Type*} (l : List I)
    (f : ℕ → I → ℝ) (g : I → ℝ) (hlim : Tendsto f atTop (nhds g))
    (hv : ∀ n,RealValleyList (l.map (f n))) : RealValleyList (l.map g) :=
  (isClosed_valley_coordinates l).mem_of_tendsto hlim (Eventually.of_forall hv)

end ExactPath
