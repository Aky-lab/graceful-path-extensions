import ExactPath.TipGapNineSlices17
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables1_7 : List (List (Fin 9)) := nineSlice1_7_0 ++ nineSlice1_7_1 ++ nineSlice1_7_2 ++ nineSlice1_7_3 ++ nineSlice1_7_4 ++ nineSlice1_7_5 ++ nineSlice1_7_6 ++ nineSlice1_7_7 ++ nineSlice1_7_8 ++ nineSlice1_7_9 ++ nineSlice1_7_10 ++ nineSlice1_7_11 ++ nineSlice1_7_12 ++ nineSlice1_7_13 ++ nineSlice1_7_14 ++ nineSlice1_7_15 ++ nineSlice1_7_16 ++ nineSlice1_7_17 ++ nineSlice1_7_18 ++ nineSlice1_7_19 ++ nineSlice1_7_20 ++ nineSlice1_7_21 ++ nineSlice1_7_22 ++ nineSlice1_7_23
theorem nineSearch1_7 : pairTables nineCode 1 7=nineTables1_7 := by
  rw [pairTables_insertionFilter nineCode 1 7 0 [2,3,4,5,6,8] (by decide) (by decide)]
  have hl : ([2,3,4,5,6,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 1 7 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 1 7 0 ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch1_7_0, nineSliceSearch1_7_1, nineSliceSearch1_7_2, nineSliceSearch1_7_3, nineSliceSearch1_7_4, nineSliceSearch1_7_5, nineSliceSearch1_7_6, nineSliceSearch1_7_7, nineSliceSearch1_7_8, nineSliceSearch1_7_9, nineSliceSearch1_7_10, nineSliceSearch1_7_11, nineSliceSearch1_7_12, nineSliceSearch1_7_13, nineSliceSearch1_7_14, nineSliceSearch1_7_15, nineSliceSearch1_7_16, nineSliceSearch1_7_17, nineSliceSearch1_7_18, nineSliceSearch1_7_19, nineSliceSearch1_7_20, nineSliceSearch1_7_21, nineSliceSearch1_7_22, nineSliceSearch1_7_23,List.append_nil]
  simp only [nineTables1_7,List.append_assoc]

end ExactPath.TipGap.Finite
