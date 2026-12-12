import ExactPath.TipGapNineSlices03
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables0_3 : List (List (Fin 9)) := nineSlice0_3_0 ++ nineSlice0_3_1 ++ nineSlice0_3_2 ++ nineSlice0_3_3 ++ nineSlice0_3_4 ++ nineSlice0_3_5 ++ nineSlice0_3_6 ++ nineSlice0_3_7 ++ nineSlice0_3_8 ++ nineSlice0_3_9 ++ nineSlice0_3_10 ++ nineSlice0_3_11 ++ nineSlice0_3_12 ++ nineSlice0_3_13 ++ nineSlice0_3_14 ++ nineSlice0_3_15 ++ nineSlice0_3_16 ++ nineSlice0_3_17 ++ nineSlice0_3_18 ++ nineSlice0_3_19 ++ nineSlice0_3_20 ++ nineSlice0_3_21 ++ nineSlice0_3_22 ++ nineSlice0_3_23
theorem nineSearch0_3 : pairTables nineCode 0 3=nineTables0_3 := by
  rw [pairTables_insertionFilter nineCode 0 3 1 [2,4,5,6,7,8] (by decide) (by decide)]
  have hl : ([2,4,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 0 3 1 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 0 3 1 ((([2,4,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch0_3_0, nineSliceSearch0_3_1, nineSliceSearch0_3_2, nineSliceSearch0_3_3, nineSliceSearch0_3_4, nineSliceSearch0_3_5, nineSliceSearch0_3_6, nineSliceSearch0_3_7, nineSliceSearch0_3_8, nineSliceSearch0_3_9, nineSliceSearch0_3_10, nineSliceSearch0_3_11, nineSliceSearch0_3_12, nineSliceSearch0_3_13, nineSliceSearch0_3_14, nineSliceSearch0_3_15, nineSliceSearch0_3_16, nineSliceSearch0_3_17, nineSliceSearch0_3_18, nineSliceSearch0_3_19, nineSliceSearch0_3_20, nineSliceSearch0_3_21, nineSliceSearch0_3_22, nineSliceSearch0_3_23,List.append_nil]
  simp only [nineTables0_3,List.append_assoc]

end ExactPath.TipGap.Finite
