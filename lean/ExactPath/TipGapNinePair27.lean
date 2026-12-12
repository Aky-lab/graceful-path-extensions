import ExactPath.TipGapNineSlices27
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables2_7 : List (List (Fin 9)) := nineSlice2_7_0 ++ nineSlice2_7_1 ++ nineSlice2_7_2 ++ nineSlice2_7_3 ++ nineSlice2_7_4 ++ nineSlice2_7_5 ++ nineSlice2_7_6 ++ nineSlice2_7_7 ++ nineSlice2_7_8 ++ nineSlice2_7_9 ++ nineSlice2_7_10 ++ nineSlice2_7_11 ++ nineSlice2_7_12 ++ nineSlice2_7_13 ++ nineSlice2_7_14 ++ nineSlice2_7_15 ++ nineSlice2_7_16 ++ nineSlice2_7_17 ++ nineSlice2_7_18 ++ nineSlice2_7_19 ++ nineSlice2_7_20 ++ nineSlice2_7_21 ++ nineSlice2_7_22 ++ nineSlice2_7_23
theorem nineSearch2_7 : pairTables nineCode 2 7=nineTables2_7 := by
  rw [pairTables_insertionFilter nineCode 2 7 0 [1,3,4,5,6,8] (by decide) (by decide)]
  have hl : ([1,3,4,5,6,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 2 7 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 2 7 0 ((([1,3,4,5,6,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch2_7_0, nineSliceSearch2_7_1, nineSliceSearch2_7_2, nineSliceSearch2_7_3, nineSliceSearch2_7_4, nineSliceSearch2_7_5, nineSliceSearch2_7_6, nineSliceSearch2_7_7, nineSliceSearch2_7_8, nineSliceSearch2_7_9, nineSliceSearch2_7_10, nineSliceSearch2_7_11, nineSliceSearch2_7_12, nineSliceSearch2_7_13, nineSliceSearch2_7_14, nineSliceSearch2_7_15, nineSliceSearch2_7_16, nineSliceSearch2_7_17, nineSliceSearch2_7_18, nineSliceSearch2_7_19, nineSliceSearch2_7_20, nineSliceSearch2_7_21, nineSliceSearch2_7_22, nineSliceSearch2_7_23,List.append_nil]
  simp only [nineTables2_7,List.append_assoc]

end ExactPath.TipGap.Finite
