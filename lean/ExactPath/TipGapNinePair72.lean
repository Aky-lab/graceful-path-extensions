import ExactPath.TipGapNineSlices72
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables7_2 : List (List (Fin 9)) := nineSlice7_2_0 ++ nineSlice7_2_1 ++ nineSlice7_2_2 ++ nineSlice7_2_3 ++ nineSlice7_2_4 ++ nineSlice7_2_5 ++ nineSlice7_2_6 ++ nineSlice7_2_7 ++ nineSlice7_2_8 ++ nineSlice7_2_9 ++ nineSlice7_2_10 ++ nineSlice7_2_11 ++ nineSlice7_2_12 ++ nineSlice7_2_13 ++ nineSlice7_2_14 ++ nineSlice7_2_15 ++ nineSlice7_2_16 ++ nineSlice7_2_17 ++ nineSlice7_2_18 ++ nineSlice7_2_19 ++ nineSlice7_2_20 ++ nineSlice7_2_21 ++ nineSlice7_2_22 ++ nineSlice7_2_23
theorem nineSearch7_2 : pairTables nineCode 7 2=nineTables7_2 := by
  rw [pairTables_insertionFilter nineCode 7 2 0 [1,3,4,5,6,8] (by decide) (by decide)]
  have hl : ([1,3,4,5,6,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 7 2 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 7 2 0 ((([1,3,4,5,6,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch7_2_0, nineSliceSearch7_2_1, nineSliceSearch7_2_2, nineSliceSearch7_2_3, nineSliceSearch7_2_4, nineSliceSearch7_2_5, nineSliceSearch7_2_6, nineSliceSearch7_2_7, nineSliceSearch7_2_8, nineSliceSearch7_2_9, nineSliceSearch7_2_10, nineSliceSearch7_2_11, nineSliceSearch7_2_12, nineSliceSearch7_2_13, nineSliceSearch7_2_14, nineSliceSearch7_2_15, nineSliceSearch7_2_16, nineSliceSearch7_2_17, nineSliceSearch7_2_18, nineSliceSearch7_2_19, nineSliceSearch7_2_20, nineSliceSearch7_2_21, nineSliceSearch7_2_22, nineSliceSearch7_2_23,List.append_nil]
  simp only [nineTables7_2,List.append_assoc]

end ExactPath.TipGap.Finite
