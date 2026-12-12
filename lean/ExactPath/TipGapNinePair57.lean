import ExactPath.TipGapNineSlices57
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables5_7 : List (List (Fin 9)) := nineSlice5_7_0 ++ nineSlice5_7_1 ++ nineSlice5_7_2 ++ nineSlice5_7_3 ++ nineSlice5_7_4 ++ nineSlice5_7_5 ++ nineSlice5_7_6 ++ nineSlice5_7_7 ++ nineSlice5_7_8 ++ nineSlice5_7_9 ++ nineSlice5_7_10 ++ nineSlice5_7_11 ++ nineSlice5_7_12 ++ nineSlice5_7_13 ++ nineSlice5_7_14 ++ nineSlice5_7_15 ++ nineSlice5_7_16 ++ nineSlice5_7_17 ++ nineSlice5_7_18 ++ nineSlice5_7_19 ++ nineSlice5_7_20 ++ nineSlice5_7_21 ++ nineSlice5_7_22 ++ nineSlice5_7_23
theorem nineSearch5_7 : pairTables nineCode 5 7=nineTables5_7 := by
  rw [pairTables_insertionFilter nineCode 5 7 0 [1,2,3,4,6,8] (by decide) (by decide)]
  have hl : ([1,2,3,4,6,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 5 7 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 5 7 0 ((([1,2,3,4,6,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch5_7_0, nineSliceSearch5_7_1, nineSliceSearch5_7_2, nineSliceSearch5_7_3, nineSliceSearch5_7_4, nineSliceSearch5_7_5, nineSliceSearch5_7_6, nineSliceSearch5_7_7, nineSliceSearch5_7_8, nineSliceSearch5_7_9, nineSliceSearch5_7_10, nineSliceSearch5_7_11, nineSliceSearch5_7_12, nineSliceSearch5_7_13, nineSliceSearch5_7_14, nineSliceSearch5_7_15, nineSliceSearch5_7_16, nineSliceSearch5_7_17, nineSliceSearch5_7_18, nineSliceSearch5_7_19, nineSliceSearch5_7_20, nineSliceSearch5_7_21, nineSliceSearch5_7_22, nineSliceSearch5_7_23,List.append_nil]
  simp only [nineTables5_7,List.append_assoc]

end ExactPath.TipGap.Finite
