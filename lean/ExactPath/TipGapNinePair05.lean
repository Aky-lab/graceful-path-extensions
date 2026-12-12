import ExactPath.TipGapNineSlices05
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables0_5 : List (List (Fin 9)) := nineSlice0_5_0 ++ nineSlice0_5_1 ++ nineSlice0_5_2 ++ nineSlice0_5_3 ++ nineSlice0_5_4 ++ nineSlice0_5_5 ++ nineSlice0_5_6 ++ nineSlice0_5_7 ++ nineSlice0_5_8 ++ nineSlice0_5_9 ++ nineSlice0_5_10 ++ nineSlice0_5_11 ++ nineSlice0_5_12 ++ nineSlice0_5_13 ++ nineSlice0_5_14 ++ nineSlice0_5_15 ++ nineSlice0_5_16 ++ nineSlice0_5_17 ++ nineSlice0_5_18 ++ nineSlice0_5_19 ++ nineSlice0_5_20 ++ nineSlice0_5_21 ++ nineSlice0_5_22 ++ nineSlice0_5_23
theorem nineSearch0_5 : pairTables nineCode 0 5=nineTables0_5 := by
  rw [pairTables_insertionFilter nineCode 0 5 1 [2,3,4,6,7,8] (by decide) (by decide)]
  have hl : ([2,3,4,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 0 5 1 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 0 5 1 ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch0_5_0, nineSliceSearch0_5_1, nineSliceSearch0_5_2, nineSliceSearch0_5_3, nineSliceSearch0_5_4, nineSliceSearch0_5_5, nineSliceSearch0_5_6, nineSliceSearch0_5_7, nineSliceSearch0_5_8, nineSliceSearch0_5_9, nineSliceSearch0_5_10, nineSliceSearch0_5_11, nineSliceSearch0_5_12, nineSliceSearch0_5_13, nineSliceSearch0_5_14, nineSliceSearch0_5_15, nineSliceSearch0_5_16, nineSliceSearch0_5_17, nineSliceSearch0_5_18, nineSliceSearch0_5_19, nineSliceSearch0_5_20, nineSliceSearch0_5_21, nineSliceSearch0_5_22, nineSliceSearch0_5_23,List.append_nil]
  simp only [nineTables0_5,List.append_assoc]

end ExactPath.TipGap.Finite
