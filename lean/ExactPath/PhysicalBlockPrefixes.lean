import ExactPath.DiscrepancyPortGeometry
import ExactPath.DiscrepancyBoundary

namespace ExactPath.NestedPacket
open scoped BigOperators

def physicalWidths {h : ℕ} (a b : Fin h → ℕ) : List ℕ :=
  List.ofFn a ++ (List.ofFn b).reverse

theorem take_sum_eq_blockPrefix {h : ℕ} (a : Fin h → ℕ) (i : Fin h) :
    ((List.ofFn a).take i.val).sum = blockPrefix a i := by
  rw [List.sum_take_ofFn,prefix_eq_filter]
  rfl

theorem physicalWidths_left_boundary {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) :
    ((physicalWidths a b).take i.val).sum = blockPrefix a i := by
  simp only [physicalWidths,List.take_append,List.length_ofFn]
  rw [Nat.sub_eq_zero_of_le i.isLt.le]
  simp only [List.take_zero,List.append_nil]
  exact take_sum_eq_blockPrefix a i

theorem take_sum_succ_blockPrefix {h : ℕ} (a : Fin h → ℕ) (i : Fin h) :
    ((List.ofFn a).take (i.val+1)).sum = blockPrefix a i+a i := by
  rw [List.sum_take_succ _ _ (by simpa using i.isLt)]
  rw [take_sum_eq_blockPrefix]
  simp

theorem physicalWidths_right_boundary {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) :
    ((physicalWidths a b).take (2*h-1-i.val)).sum = rightBlockStart a b i := by
  have hi := i.isLt
  have htake : h ≤ 2*h-1-i.val := by omega
  have hsub : h-(2*h-1-i.val-h)=i.val+1 := by omega
  have hh := List.sum_take_add_sum_drop (List.ofFn b) (i.val+1)
  rw [take_sum_succ_blockPrefix,List.sum_ofFn] at hh
  simp only [physicalWidths,List.take_append,List.length_ofFn,List.sum_append,
    List.take_reverse,List.sum_reverse]
  rw [List.take_of_length_le (by simpa using htake),List.sum_ofFn,
    hsub]
  unfold rightBlockStart
  omega

theorem physicalWidths_reverse {h : ℕ} (a b : Fin h → ℕ) :
    (physicalWidths a b).reverse=physicalWidths b a := by
  simp [physicalWidths,List.reverse_append]

/-- Width/error coordinates represent the literal natural physical block list. -/
theorem physicalBlocks_ofFn {h : ℕ} (a b : Fin h → ℕ) :
    Discrepancy.physicalBlocks
      (fun i : Fin h => ((a i : ℝ)+(b i : ℝ))/2)
      (fun i : Fin h => ((a i : ℝ)-(b i : ℝ))/2)
      (List.ofFn id) = (physicalWidths a b).map (fun n : ℕ => (n : ℝ)) := by
  unfold Discrepancy.physicalBlocks physicalWidths
  simp only [List.map_append,List.map_reverse, List.map_ofFn,Function.comp_def]
  have ha : (fun x : Fin h => ((a x : ℝ)+(b x : ℝ))/2+((a x : ℝ)-(b x : ℝ))/2) = (fun x => (a x : ℝ)) := by funext x; ring
  have hb : (fun x : Fin h => ((a x : ℝ)+(b x : ℝ))/2-((a x : ℝ)-(b x : ℝ))/2) = (fun x => (b x : ℝ)) := by funext x; ring
  simpa only [id_eq,ha,hb]

theorem real_prefix_nat (l : List ℕ) (k : ℕ) :
    Discrepancy.prefixSum id (l.map (fun n : ℕ => (n : ℝ))) k =
      ((l.take k).sum : ℝ) := by
  simp only [Discrepancy.prefixSum, ← List.map_take,List.map_map,Function.comp_def,id_eq]
  norm_cast

/-- The discrepancy boundary on a left block is its actual nested rank start. -/
theorem discrepancy_left_boundary {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) :
    Discrepancy.prefixSum id
      (Discrepancy.physicalBlocks
        (fun j : Fin h => ((a j : ℝ)+(b j : ℝ))/2)
        (fun j : Fin h => ((a j : ℝ)-(b j : ℝ))/2) (List.ofFn id)) i.val =
      (blockPrefix a i : ℝ) := by
  rw [physicalBlocks_ofFn,real_prefix_nat,physicalWidths_left_boundary]

theorem discrepancy_right_boundary {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) :
    Discrepancy.prefixSum id
      (Discrepancy.physicalBlocks
        (fun j : Fin h => ((a j : ℝ)+(b j : ℝ))/2)
        (fun j : Fin h => ((a j : ℝ)-(b j : ℝ))/2) (List.ofFn id))
      (2*h-1-i.val) = (rightBlockStart a b i : ℝ) := by
  rw [physicalBlocks_ofFn,real_prefix_nat,physicalWidths_right_boundary]

theorem drop_sum_eq_innerOrder {h : ℕ} (n : Fin h → ℕ) (i : Fin h) :
    ((List.ofFn n).drop (i.val+1)).sum = innerOrder n i := by
  have hp := total_partition n i
  have hh := List.sum_take_add_sum_drop (List.ofFn n) (i.val+1)
  rw [take_sum_succ_blockPrefix,List.sum_ofFn] at hh
  omega

/-- Discrepancy vacancies are exactly the holes in the nested-packet palette. -/
theorem vacancy_eq_innerOrder {h : ℕ} (n : Fin h → ℕ) (i : Fin h) :
    Discrepancy.vacancy (fun j : Fin h => (n j : ℝ)/2) (List.ofFn id)
      (h-1-i.val) = (innerOrder n i : ℝ) := by
  have hi := i.isLt
  have hk : h-(h-1-i.val)=i.val+1 := by omega
  unfold Discrepancy.vacancy
  rw [List.length_ofFn,hk]
  have he : ((List.drop (i.val+1) (List.ofFn id)).map
      (fun j : Fin h => (n j : ℝ)/2)).sum =
      (((List.ofFn n).drop (i.val+1)).sum : ℝ)/2 := by
    have hd : ∀ l : List (Fin h),
        (l.map (fun j => (n j : ℝ)/2)).sum = (l.map (fun j => (n j : ℝ))).sum/2 := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih,add_div]
    rw [hd]
    congr 1
    rw [List.map_drop, List.map_ofFn]
    simp only [Function.comp_def,id_eq]
    norm_cast
    simp [List.map_drop,List.map_ofFn,Function.comp_def]
  rw [he,drop_sum_eq_innerOrder]
  ring

end ExactPath.NestedPacket
