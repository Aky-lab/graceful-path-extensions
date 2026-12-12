import ExactPath.TipGapNineSlices53
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables5_3 : List (List (Fin 9)) := nineSlice5_3_0 ++ nineSlice5_3_1 ++ nineSlice5_3_2 ++ nineSlice5_3_3 ++ nineSlice5_3_4 ++ nineSlice5_3_5 ++ nineSlice5_3_6 ++ nineSlice5_3_7 ++ nineSlice5_3_8 ++ nineSlice5_3_9 ++ nineSlice5_3_10 ++ nineSlice5_3_11 ++ nineSlice5_3_12 ++ nineSlice5_3_13 ++ nineSlice5_3_14 ++ nineSlice5_3_15 ++ nineSlice5_3_16 ++ nineSlice5_3_17 ++ nineSlice5_3_18 ++ nineSlice5_3_19 ++ nineSlice5_3_20 ++ nineSlice5_3_21 ++ nineSlice5_3_22 ++ nineSlice5_3_23
theorem nineSearch5_3 : pairTables nineCode 5 3=nineTables5_3 := by
  rw [pairTables_insertionFilter nineCode 5 3 0 [1,2,4,6,7,8] (by decide) (by decide)]
  have hl : ([1,2,4,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 5 3 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 5 3 0 ((([1,2,4,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch5_3_0, nineSliceSearch5_3_1, nineSliceSearch5_3_2, nineSliceSearch5_3_3, nineSliceSearch5_3_4, nineSliceSearch5_3_5, nineSliceSearch5_3_6, nineSliceSearch5_3_7, nineSliceSearch5_3_8, nineSliceSearch5_3_9, nineSliceSearch5_3_10, nineSliceSearch5_3_11, nineSliceSearch5_3_12, nineSliceSearch5_3_13, nineSliceSearch5_3_14, nineSliceSearch5_3_15, nineSliceSearch5_3_16, nineSliceSearch5_3_17, nineSliceSearch5_3_18, nineSliceSearch5_3_19, nineSliceSearch5_3_20, nineSliceSearch5_3_21, nineSliceSearch5_3_22, nineSliceSearch5_3_23,List.append_nil]
  simp only [nineTables5_3,List.append_assoc]

end ExactPath.TipGap.Finite
