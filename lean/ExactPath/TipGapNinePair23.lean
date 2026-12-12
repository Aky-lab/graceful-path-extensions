import ExactPath.TipGapNineSlices23
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables2_3 : List (List (Fin 9)) := nineSlice2_3_0 ++ nineSlice2_3_1 ++ nineSlice2_3_2 ++ nineSlice2_3_3 ++ nineSlice2_3_4 ++ nineSlice2_3_5 ++ nineSlice2_3_6 ++ nineSlice2_3_7 ++ nineSlice2_3_8 ++ nineSlice2_3_9 ++ nineSlice2_3_10 ++ nineSlice2_3_11 ++ nineSlice2_3_12 ++ nineSlice2_3_13 ++ nineSlice2_3_14 ++ nineSlice2_3_15 ++ nineSlice2_3_16 ++ nineSlice2_3_17 ++ nineSlice2_3_18 ++ nineSlice2_3_19 ++ nineSlice2_3_20 ++ nineSlice2_3_21 ++ nineSlice2_3_22 ++ nineSlice2_3_23
theorem nineSearch2_3 : pairTables nineCode 2 3=nineTables2_3 := by
  rw [pairTables_insertionFilter nineCode 2 3 0 [1,4,5,6,7,8] (by decide) (by decide)]
  have hl : ([1,4,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 2 3 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 2 3 0 ((([1,4,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch2_3_0, nineSliceSearch2_3_1, nineSliceSearch2_3_2, nineSliceSearch2_3_3, nineSliceSearch2_3_4, nineSliceSearch2_3_5, nineSliceSearch2_3_6, nineSliceSearch2_3_7, nineSliceSearch2_3_8, nineSliceSearch2_3_9, nineSliceSearch2_3_10, nineSliceSearch2_3_11, nineSliceSearch2_3_12, nineSliceSearch2_3_13, nineSliceSearch2_3_14, nineSliceSearch2_3_15, nineSliceSearch2_3_16, nineSliceSearch2_3_17, nineSliceSearch2_3_18, nineSliceSearch2_3_19, nineSliceSearch2_3_20, nineSliceSearch2_3_21, nineSliceSearch2_3_22, nineSliceSearch2_3_23,List.append_nil]
  simp only [nineTables2_3,List.append_assoc]

end ExactPath.TipGap.Finite
