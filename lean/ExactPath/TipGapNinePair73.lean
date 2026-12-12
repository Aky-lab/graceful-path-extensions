import ExactPath.TipGapNineSlices73
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables7_3 : List (List (Fin 9)) := nineSlice7_3_0 ++ nineSlice7_3_1 ++ nineSlice7_3_2 ++ nineSlice7_3_3 ++ nineSlice7_3_4 ++ nineSlice7_3_5 ++ nineSlice7_3_6 ++ nineSlice7_3_7 ++ nineSlice7_3_8 ++ nineSlice7_3_9 ++ nineSlice7_3_10 ++ nineSlice7_3_11 ++ nineSlice7_3_12 ++ nineSlice7_3_13 ++ nineSlice7_3_14 ++ nineSlice7_3_15 ++ nineSlice7_3_16 ++ nineSlice7_3_17 ++ nineSlice7_3_18 ++ nineSlice7_3_19 ++ nineSlice7_3_20 ++ nineSlice7_3_21 ++ nineSlice7_3_22 ++ nineSlice7_3_23
theorem nineSearch7_3 : pairTables nineCode 7 3=nineTables7_3 := by
  rw [pairTables_insertionFilter nineCode 7 3 0 [1,2,4,5,6,8] (by decide) (by decide)]
  have hl : ([1,2,4,5,6,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 7 3 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 7 3 0 ((([1,2,4,5,6,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch7_3_0, nineSliceSearch7_3_1, nineSliceSearch7_3_2, nineSliceSearch7_3_3, nineSliceSearch7_3_4, nineSliceSearch7_3_5, nineSliceSearch7_3_6, nineSliceSearch7_3_7, nineSliceSearch7_3_8, nineSliceSearch7_3_9, nineSliceSearch7_3_10, nineSliceSearch7_3_11, nineSliceSearch7_3_12, nineSliceSearch7_3_13, nineSliceSearch7_3_14, nineSliceSearch7_3_15, nineSliceSearch7_3_16, nineSliceSearch7_3_17, nineSliceSearch7_3_18, nineSliceSearch7_3_19, nineSliceSearch7_3_20, nineSliceSearch7_3_21, nineSliceSearch7_3_22, nineSliceSearch7_3_23,List.append_nil]
  simp only [nineTables7_3,List.append_assoc]

end ExactPath.TipGap.Finite
