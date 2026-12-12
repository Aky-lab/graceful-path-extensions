import ExactPath.TipGapNineSlices70
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables7_0 : List (List (Fin 9)) := nineSlice7_0_0 ++ nineSlice7_0_1 ++ nineSlice7_0_2 ++ nineSlice7_0_3 ++ nineSlice7_0_4 ++ nineSlice7_0_5 ++ nineSlice7_0_6 ++ nineSlice7_0_7 ++ nineSlice7_0_8 ++ nineSlice7_0_9 ++ nineSlice7_0_10 ++ nineSlice7_0_11 ++ nineSlice7_0_12 ++ nineSlice7_0_13 ++ nineSlice7_0_14 ++ nineSlice7_0_15 ++ nineSlice7_0_16 ++ nineSlice7_0_17 ++ nineSlice7_0_18 ++ nineSlice7_0_19 ++ nineSlice7_0_20 ++ nineSlice7_0_21 ++ nineSlice7_0_22 ++ nineSlice7_0_23
theorem nineSearch7_0 : pairTables nineCode 7 0=nineTables7_0 := by
  rw [pairTables_insertionFilter nineCode 7 0 1 [2,3,4,5,6,8] (by decide) (by decide)]
  have hl : ([2,3,4,5,6,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 7 0 1 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 7 0 1 ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch7_0_0, nineSliceSearch7_0_1, nineSliceSearch7_0_2, nineSliceSearch7_0_3, nineSliceSearch7_0_4, nineSliceSearch7_0_5, nineSliceSearch7_0_6, nineSliceSearch7_0_7, nineSliceSearch7_0_8, nineSliceSearch7_0_9, nineSliceSearch7_0_10, nineSliceSearch7_0_11, nineSliceSearch7_0_12, nineSliceSearch7_0_13, nineSliceSearch7_0_14, nineSliceSearch7_0_15, nineSliceSearch7_0_16, nineSliceSearch7_0_17, nineSliceSearch7_0_18, nineSliceSearch7_0_19, nineSliceSearch7_0_20, nineSliceSearch7_0_21, nineSliceSearch7_0_22, nineSliceSearch7_0_23,List.append_nil]
  simp only [nineTables7_0,List.append_assoc]

end ExactPath.TipGap.Finite
