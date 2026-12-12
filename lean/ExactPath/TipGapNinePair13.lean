import ExactPath.TipGapNineSlices13
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables1_3 : List (List (Fin 9)) := nineSlice1_3_0 ++ nineSlice1_3_1 ++ nineSlice1_3_2 ++ nineSlice1_3_3 ++ nineSlice1_3_4 ++ nineSlice1_3_5 ++ nineSlice1_3_6 ++ nineSlice1_3_7 ++ nineSlice1_3_8 ++ nineSlice1_3_9 ++ nineSlice1_3_10 ++ nineSlice1_3_11 ++ nineSlice1_3_12 ++ nineSlice1_3_13 ++ nineSlice1_3_14 ++ nineSlice1_3_15 ++ nineSlice1_3_16 ++ nineSlice1_3_17 ++ nineSlice1_3_18 ++ nineSlice1_3_19 ++ nineSlice1_3_20 ++ nineSlice1_3_21 ++ nineSlice1_3_22 ++ nineSlice1_3_23
theorem nineSearch1_3 : pairTables nineCode 1 3=nineTables1_3 := by
  rw [pairTables_insertionFilter nineCode 1 3 0 [2,4,5,6,7,8] (by decide) (by decide)]
  have hl : ([2,4,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 1 3 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 1 3 0 ((([2,4,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch1_3_0, nineSliceSearch1_3_1, nineSliceSearch1_3_2, nineSliceSearch1_3_3, nineSliceSearch1_3_4, nineSliceSearch1_3_5, nineSliceSearch1_3_6, nineSliceSearch1_3_7, nineSliceSearch1_3_8, nineSliceSearch1_3_9, nineSliceSearch1_3_10, nineSliceSearch1_3_11, nineSliceSearch1_3_12, nineSliceSearch1_3_13, nineSliceSearch1_3_14, nineSliceSearch1_3_15, nineSliceSearch1_3_16, nineSliceSearch1_3_17, nineSliceSearch1_3_18, nineSliceSearch1_3_19, nineSliceSearch1_3_20, nineSliceSearch1_3_21, nineSliceSearch1_3_22, nineSliceSearch1_3_23,List.append_nil]
  simp only [nineTables1_3,List.append_assoc]

end ExactPath.TipGap.Finite
