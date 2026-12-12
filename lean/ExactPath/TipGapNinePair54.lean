import ExactPath.TipGapNineSlices54
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables5_4 : List (List (Fin 9)) := nineSlice5_4_0 ++ nineSlice5_4_1 ++ nineSlice5_4_2 ++ nineSlice5_4_3 ++ nineSlice5_4_4 ++ nineSlice5_4_5 ++ nineSlice5_4_6 ++ nineSlice5_4_7 ++ nineSlice5_4_8 ++ nineSlice5_4_9 ++ nineSlice5_4_10 ++ nineSlice5_4_11 ++ nineSlice5_4_12 ++ nineSlice5_4_13 ++ nineSlice5_4_14 ++ nineSlice5_4_15 ++ nineSlice5_4_16 ++ nineSlice5_4_17 ++ nineSlice5_4_18 ++ nineSlice5_4_19 ++ nineSlice5_4_20 ++ nineSlice5_4_21 ++ nineSlice5_4_22 ++ nineSlice5_4_23
theorem nineSearch5_4 : pairTables nineCode 5 4=nineTables5_4 := by
  rw [pairTables_insertionFilter nineCode 5 4 0 [1,2,3,6,7,8] (by decide) (by decide)]
  have hl : ([1,2,3,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 5 4 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 5 4 0 ((([1,2,3,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch5_4_0, nineSliceSearch5_4_1, nineSliceSearch5_4_2, nineSliceSearch5_4_3, nineSliceSearch5_4_4, nineSliceSearch5_4_5, nineSliceSearch5_4_6, nineSliceSearch5_4_7, nineSliceSearch5_4_8, nineSliceSearch5_4_9, nineSliceSearch5_4_10, nineSliceSearch5_4_11, nineSliceSearch5_4_12, nineSliceSearch5_4_13, nineSliceSearch5_4_14, nineSliceSearch5_4_15, nineSliceSearch5_4_16, nineSliceSearch5_4_17, nineSliceSearch5_4_18, nineSliceSearch5_4_19, nineSliceSearch5_4_20, nineSliceSearch5_4_21, nineSliceSearch5_4_22, nineSliceSearch5_4_23,List.append_nil]
  simp only [nineTables5_4,List.append_assoc]

end ExactPath.TipGap.Finite
