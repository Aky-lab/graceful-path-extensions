import ExactPath.TipGapNineSlices50
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables5_0 : List (List (Fin 9)) := nineSlice5_0_0 ++ nineSlice5_0_1 ++ nineSlice5_0_2 ++ nineSlice5_0_3 ++ nineSlice5_0_4 ++ nineSlice5_0_5 ++ nineSlice5_0_6 ++ nineSlice5_0_7 ++ nineSlice5_0_8 ++ nineSlice5_0_9 ++ nineSlice5_0_10 ++ nineSlice5_0_11 ++ nineSlice5_0_12 ++ nineSlice5_0_13 ++ nineSlice5_0_14 ++ nineSlice5_0_15 ++ nineSlice5_0_16 ++ nineSlice5_0_17 ++ nineSlice5_0_18 ++ nineSlice5_0_19 ++ nineSlice5_0_20 ++ nineSlice5_0_21 ++ nineSlice5_0_22 ++ nineSlice5_0_23
theorem nineSearch5_0 : pairTables nineCode 5 0=nineTables5_0 := by
  rw [pairTables_insertionFilter nineCode 5 0 1 [2,3,4,6,7,8] (by decide) (by decide)]
  have hl : ([2,3,4,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 5 0 1 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 5 0 1 ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch5_0_0, nineSliceSearch5_0_1, nineSliceSearch5_0_2, nineSliceSearch5_0_3, nineSliceSearch5_0_4, nineSliceSearch5_0_5, nineSliceSearch5_0_6, nineSliceSearch5_0_7, nineSliceSearch5_0_8, nineSliceSearch5_0_9, nineSliceSearch5_0_10, nineSliceSearch5_0_11, nineSliceSearch5_0_12, nineSliceSearch5_0_13, nineSliceSearch5_0_14, nineSliceSearch5_0_15, nineSliceSearch5_0_16, nineSliceSearch5_0_17, nineSliceSearch5_0_18, nineSliceSearch5_0_19, nineSliceSearch5_0_20, nineSliceSearch5_0_21, nineSliceSearch5_0_22, nineSliceSearch5_0_23,List.append_nil]
  simp only [nineTables5_0,List.append_assoc]

end ExactPath.TipGap.Finite
