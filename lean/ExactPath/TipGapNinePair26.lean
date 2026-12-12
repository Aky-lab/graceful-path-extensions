import ExactPath.TipGapNineSlices26
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables2_6 : List (List (Fin 9)) := nineSlice2_6_0 ++ nineSlice2_6_1 ++ nineSlice2_6_2 ++ nineSlice2_6_3 ++ nineSlice2_6_4 ++ nineSlice2_6_5 ++ nineSlice2_6_6 ++ nineSlice2_6_7 ++ nineSlice2_6_8 ++ nineSlice2_6_9 ++ nineSlice2_6_10 ++ nineSlice2_6_11 ++ nineSlice2_6_12 ++ nineSlice2_6_13 ++ nineSlice2_6_14 ++ nineSlice2_6_15 ++ nineSlice2_6_16 ++ nineSlice2_6_17 ++ nineSlice2_6_18 ++ nineSlice2_6_19 ++ nineSlice2_6_20 ++ nineSlice2_6_21 ++ nineSlice2_6_22 ++ nineSlice2_6_23
theorem nineSearch2_6 : pairTables nineCode 2 6=nineTables2_6 := by
  rw [pairTables_insertionFilter nineCode 2 6 0 [1,3,4,5,7,8] (by decide) (by decide)]
  have hl : ([1,3,4,5,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 2 6 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 2 6 0 ((([1,3,4,5,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch2_6_0, nineSliceSearch2_6_1, nineSliceSearch2_6_2, nineSliceSearch2_6_3, nineSliceSearch2_6_4, nineSliceSearch2_6_5, nineSliceSearch2_6_6, nineSliceSearch2_6_7, nineSliceSearch2_6_8, nineSliceSearch2_6_9, nineSliceSearch2_6_10, nineSliceSearch2_6_11, nineSliceSearch2_6_12, nineSliceSearch2_6_13, nineSliceSearch2_6_14, nineSliceSearch2_6_15, nineSliceSearch2_6_16, nineSliceSearch2_6_17, nineSliceSearch2_6_18, nineSliceSearch2_6_19, nineSliceSearch2_6_20, nineSliceSearch2_6_21, nineSliceSearch2_6_22, nineSliceSearch2_6_23,List.append_nil]
  simp only [nineTables2_6,List.append_assoc]

end ExactPath.TipGap.Finite
