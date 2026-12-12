import ExactPath.TipGapNineSlices14
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables1_4 : List (List (Fin 9)) := nineSlice1_4_0 ++ nineSlice1_4_1 ++ nineSlice1_4_2 ++ nineSlice1_4_3 ++ nineSlice1_4_4 ++ nineSlice1_4_5 ++ nineSlice1_4_6 ++ nineSlice1_4_7 ++ nineSlice1_4_8 ++ nineSlice1_4_9 ++ nineSlice1_4_10 ++ nineSlice1_4_11 ++ nineSlice1_4_12 ++ nineSlice1_4_13 ++ nineSlice1_4_14 ++ nineSlice1_4_15 ++ nineSlice1_4_16 ++ nineSlice1_4_17 ++ nineSlice1_4_18 ++ nineSlice1_4_19 ++ nineSlice1_4_20 ++ nineSlice1_4_21 ++ nineSlice1_4_22 ++ nineSlice1_4_23
theorem nineSearch1_4 : pairTables nineCode 1 4=nineTables1_4 := by
  rw [pairTables_insertionFilter nineCode 1 4 0 [2,3,5,6,7,8] (by decide) (by decide)]
  have hl : ([2,3,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 1 4 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 1 4 0 ((([2,3,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch1_4_0, nineSliceSearch1_4_1, nineSliceSearch1_4_2, nineSliceSearch1_4_3, nineSliceSearch1_4_4, nineSliceSearch1_4_5, nineSliceSearch1_4_6, nineSliceSearch1_4_7, nineSliceSearch1_4_8, nineSliceSearch1_4_9, nineSliceSearch1_4_10, nineSliceSearch1_4_11, nineSliceSearch1_4_12, nineSliceSearch1_4_13, nineSliceSearch1_4_14, nineSliceSearch1_4_15, nineSliceSearch1_4_16, nineSliceSearch1_4_17, nineSliceSearch1_4_18, nineSliceSearch1_4_19, nineSliceSearch1_4_20, nineSliceSearch1_4_21, nineSliceSearch1_4_22, nineSliceSearch1_4_23,List.append_nil]
  simp only [nineTables1_4,List.append_assoc]

end ExactPath.TipGap.Finite
