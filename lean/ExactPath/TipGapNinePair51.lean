import ExactPath.TipGapNineSlices51
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables5_1 : List (List (Fin 9)) := nineSlice5_1_0 ++ nineSlice5_1_1 ++ nineSlice5_1_2 ++ nineSlice5_1_3 ++ nineSlice5_1_4 ++ nineSlice5_1_5 ++ nineSlice5_1_6 ++ nineSlice5_1_7 ++ nineSlice5_1_8 ++ nineSlice5_1_9 ++ nineSlice5_1_10 ++ nineSlice5_1_11 ++ nineSlice5_1_12 ++ nineSlice5_1_13 ++ nineSlice5_1_14 ++ nineSlice5_1_15 ++ nineSlice5_1_16 ++ nineSlice5_1_17 ++ nineSlice5_1_18 ++ nineSlice5_1_19 ++ nineSlice5_1_20 ++ nineSlice5_1_21 ++ nineSlice5_1_22 ++ nineSlice5_1_23
theorem nineSearch5_1 : pairTables nineCode 5 1=nineTables5_1 := by
  rw [pairTables_insertionFilter nineCode 5 1 0 [2,3,4,6,7,8] (by decide) (by decide)]
  have hl : ([2,3,4,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 5 1 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 5 1 0 ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch5_1_0, nineSliceSearch5_1_1, nineSliceSearch5_1_2, nineSliceSearch5_1_3, nineSliceSearch5_1_4, nineSliceSearch5_1_5, nineSliceSearch5_1_6, nineSliceSearch5_1_7, nineSliceSearch5_1_8, nineSliceSearch5_1_9, nineSliceSearch5_1_10, nineSliceSearch5_1_11, nineSliceSearch5_1_12, nineSliceSearch5_1_13, nineSliceSearch5_1_14, nineSliceSearch5_1_15, nineSliceSearch5_1_16, nineSliceSearch5_1_17, nineSliceSearch5_1_18, nineSliceSearch5_1_19, nineSliceSearch5_1_20, nineSliceSearch5_1_21, nineSliceSearch5_1_22, nineSliceSearch5_1_23,List.append_nil]
  simp only [nineTables5_1,List.append_assoc]

end ExactPath.TipGap.Finite
