import ExactPath.TipGapNineSlices71
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables7_1 : List (List (Fin 9)) := nineSlice7_1_0 ++ nineSlice7_1_1 ++ nineSlice7_1_2 ++ nineSlice7_1_3 ++ nineSlice7_1_4 ++ nineSlice7_1_5 ++ nineSlice7_1_6 ++ nineSlice7_1_7 ++ nineSlice7_1_8 ++ nineSlice7_1_9 ++ nineSlice7_1_10 ++ nineSlice7_1_11 ++ nineSlice7_1_12 ++ nineSlice7_1_13 ++ nineSlice7_1_14 ++ nineSlice7_1_15 ++ nineSlice7_1_16 ++ nineSlice7_1_17 ++ nineSlice7_1_18 ++ nineSlice7_1_19 ++ nineSlice7_1_20 ++ nineSlice7_1_21 ++ nineSlice7_1_22 ++ nineSlice7_1_23
theorem nineSearch7_1 : pairTables nineCode 7 1=nineTables7_1 := by
  rw [pairTables_insertionFilter nineCode 7 1 0 [2,3,4,5,6,8] (by decide) (by decide)]
  have hl : ([2,3,4,5,6,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 7 1 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 7 1 0 ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch7_1_0, nineSliceSearch7_1_1, nineSliceSearch7_1_2, nineSliceSearch7_1_3, nineSliceSearch7_1_4, nineSliceSearch7_1_5, nineSliceSearch7_1_6, nineSliceSearch7_1_7, nineSliceSearch7_1_8, nineSliceSearch7_1_9, nineSliceSearch7_1_10, nineSliceSearch7_1_11, nineSliceSearch7_1_12, nineSliceSearch7_1_13, nineSliceSearch7_1_14, nineSliceSearch7_1_15, nineSliceSearch7_1_16, nineSliceSearch7_1_17, nineSliceSearch7_1_18, nineSliceSearch7_1_19, nineSliceSearch7_1_20, nineSliceSearch7_1_21, nineSliceSearch7_1_22, nineSliceSearch7_1_23,List.append_nil]
  simp only [nineTables7_1,List.append_assoc]

end ExactPath.TipGap.Finite
