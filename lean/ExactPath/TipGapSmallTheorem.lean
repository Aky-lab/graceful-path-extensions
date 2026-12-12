import ExactPath.TipGapSixTheorem
import ExactPath.TipGapSmallCountCertificates
import ExactPath.TipGapSmallWitnesses

namespace ExactPath.TipGap.Finite
universe u

/-- Exact coverage of the nine-vertex checker example. -/
theorem nine_orders_complete (f : GracefulLabeling (codeGraph nineCode) 8) :
    List.ofFn f.label∈nineOrders := by
  rw [← nineOrders_exact]
  exact countedTables_complete (by omega) nineCode_good f

theorem nine_orders_sound {t : List (Fin 9)} (ht : t∈nineOrders) :
    ∃ f : GracefulLabeling (codeGraph nineCode) 8, List.ofFn f.label=t := by
  apply countedTables_sound nineCode_good
  rwa [nineOrders_exact]

theorem nine_no_encoded_adjacent : ¬EncodedAdjacent nineCode 8 := by
  rintro ⟨f,x,y,hxy,H,hH⟩
  have hne : x≠y := by intro h; subst y; simp at hxy
  have hh := jointTablesFor_complete (by omega) nineCode_good 8
    (fun x y => Nat.dist x y=1) f x y hxy hne H hH
  change List.ofFn f.label∈adjacentTables nineCode 8 at hh
  rw [nine_adjacent_empty] at hh
  simp at hh

theorem nine_no_literal_adjacent : ¬HasAdjacent (codeGraph nineCode) 8 :=
  fun h => nine_no_encoded_adjacent (literal_adjacent_encoded nineCode_good 8 h)

/-- The 36 joint-success predecessor tables are exactly those permitting
separated slots in the literal nine-vertex source graph. -/
theorem nine_joint_table_iff_separated (t : List (Fin 9)) :
    t∈jointTables nineCode 8 ↔
      ∃ f : GracefulLabeling (codeGraph nineCode) 8, List.ofFn f.label=t ∧
        ∃ x y : Fin 11, 1<Nat.dist x.val y.val ∧
          ∃ H : GracefulLabeling (codeGraph (finalCode nineCode 8)) 10,
            ∀ v, (H.label v).val=jointNat f.label x y v := by
  constructor
  · intro ht
    obtain ⟨f,hf,x,y,hxy,H,hH⟩ := jointTablesFor_sound nineCode_good 8
      (fun x y => x≠y) (fun _ _ h => h) ht
    refine ⟨f,hf,x,y,?_,H,hH⟩
    have hno : Nat.dist x.val y.val≠1 := fun h =>
      nine_no_encoded_adjacent ⟨f,x,y,h,H,hH⟩
    simp only [Nat.dist] at hno ⊢
    omega
  · rintro ⟨f,hf,x,y,hxy,H,hH⟩
    rw [← hf]
    have hne : x≠y := by intro h; subst y; simp at hxy
    apply jointTablesFor_complete (by omega) nineCode_good 8
      (fun x y => x≠y) f x y (fun h => hne (Fin.ext h)) hne H hH

/-- Exact numerical totals from the other two checker examples. Each counted
list has kernel-checked nonduplication and the generic graph-level
soundness/completeness theorems in `TipGapFiniteSuccessCounts`. -/
theorem small_named_order_totals :
    sixOrders.length=12 ∧ (firstRecords sixCode 1).length=16 ∧
      sequentialTables sixCode 1=[] ∧
    nineOrders.length=360 ∧ (jointTables nineCode 8).length=36 ∧
      (sequentialTables nineCode 8).length=12 ∧ adjacentTables nineCode 8=[] :=
  ⟨sixOrders_count,six_first_record_count,six_sequential_empty,nineOrders_count,
    nine_joint_order_count,nine_sequential_order_count,nine_adjacent_empty⟩

end ExactPath.TipGap.Finite
