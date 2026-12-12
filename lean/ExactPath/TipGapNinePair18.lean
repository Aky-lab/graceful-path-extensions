import ExactPath.TipGapNineSlices18
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables1_8 : List (List (Fin 9)) := nineSlice1_8_0 ++ nineSlice1_8_1 ++ nineSlice1_8_2 ++ nineSlice1_8_3 ++ nineSlice1_8_4 ++ nineSlice1_8_5 ++ nineSlice1_8_6 ++ nineSlice1_8_7 ++ nineSlice1_8_8 ++ nineSlice1_8_9 ++ nineSlice1_8_10 ++ nineSlice1_8_11 ++ nineSlice1_8_12 ++ nineSlice1_8_13 ++ nineSlice1_8_14 ++ nineSlice1_8_15 ++ nineSlice1_8_16 ++ nineSlice1_8_17 ++ nineSlice1_8_18 ++ nineSlice1_8_19 ++ nineSlice1_8_20 ++ nineSlice1_8_21 ++ nineSlice1_8_22 ++ nineSlice1_8_23
theorem nineSearch1_8 : pairTables nineCode 1 8=nineTables1_8 := by
  rw [pairTables_insertionFilter nineCode 1 8 0 [2,3,4,5,6,7] (by decide) (by decide)]
  have hl : ([2,3,4,5,6,7] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 1 8 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 1 8 0 ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch1_8_0, nineSliceSearch1_8_1, nineSliceSearch1_8_2, nineSliceSearch1_8_3, nineSliceSearch1_8_4, nineSliceSearch1_8_5, nineSliceSearch1_8_6, nineSliceSearch1_8_7, nineSliceSearch1_8_8, nineSliceSearch1_8_9, nineSliceSearch1_8_10, nineSliceSearch1_8_11, nineSliceSearch1_8_12, nineSliceSearch1_8_13, nineSliceSearch1_8_14, nineSliceSearch1_8_15, nineSliceSearch1_8_16, nineSliceSearch1_8_17, nineSliceSearch1_8_18, nineSliceSearch1_8_19, nineSliceSearch1_8_20, nineSliceSearch1_8_21, nineSliceSearch1_8_22, nineSliceSearch1_8_23,List.append_nil]
  simp only [nineTables1_8,List.append_assoc]

end ExactPath.TipGap.Finite
