import ExactPath.TipGapNineSlices56
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables5_6 : List (List (Fin 9)) := nineSlice5_6_0 ++ nineSlice5_6_1 ++ nineSlice5_6_2 ++ nineSlice5_6_3 ++ nineSlice5_6_4 ++ nineSlice5_6_5 ++ nineSlice5_6_6 ++ nineSlice5_6_7 ++ nineSlice5_6_8 ++ nineSlice5_6_9 ++ nineSlice5_6_10 ++ nineSlice5_6_11 ++ nineSlice5_6_12 ++ nineSlice5_6_13 ++ nineSlice5_6_14 ++ nineSlice5_6_15 ++ nineSlice5_6_16 ++ nineSlice5_6_17 ++ nineSlice5_6_18 ++ nineSlice5_6_19 ++ nineSlice5_6_20 ++ nineSlice5_6_21 ++ nineSlice5_6_22 ++ nineSlice5_6_23
theorem nineSearch5_6 : pairTables nineCode 5 6=nineTables5_6 := by
  rw [pairTables_insertionFilter nineCode 5 6 0 [1,2,3,4,7,8] (by decide) (by decide)]
  have hl : ([1,2,3,4,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 5 6 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 5 6 0 ((([1,2,3,4,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch5_6_0, nineSliceSearch5_6_1, nineSliceSearch5_6_2, nineSliceSearch5_6_3, nineSliceSearch5_6_4, nineSliceSearch5_6_5, nineSliceSearch5_6_6, nineSliceSearch5_6_7, nineSliceSearch5_6_8, nineSliceSearch5_6_9, nineSliceSearch5_6_10, nineSliceSearch5_6_11, nineSliceSearch5_6_12, nineSliceSearch5_6_13, nineSliceSearch5_6_14, nineSliceSearch5_6_15, nineSliceSearch5_6_16, nineSliceSearch5_6_17, nineSliceSearch5_6_18, nineSliceSearch5_6_19, nineSliceSearch5_6_20, nineSliceSearch5_6_21, nineSliceSearch5_6_22, nineSliceSearch5_6_23,List.append_nil]
  simp only [nineTables5_6,List.append_assoc]

end ExactPath.TipGap.Finite
