import ExactPath.TipGapNineSlices24
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables2_4 : List (List (Fin 9)) := nineSlice2_4_0 ++ nineSlice2_4_1 ++ nineSlice2_4_2 ++ nineSlice2_4_3 ++ nineSlice2_4_4 ++ nineSlice2_4_5 ++ nineSlice2_4_6 ++ nineSlice2_4_7 ++ nineSlice2_4_8 ++ nineSlice2_4_9 ++ nineSlice2_4_10 ++ nineSlice2_4_11 ++ nineSlice2_4_12 ++ nineSlice2_4_13 ++ nineSlice2_4_14 ++ nineSlice2_4_15 ++ nineSlice2_4_16 ++ nineSlice2_4_17 ++ nineSlice2_4_18 ++ nineSlice2_4_19 ++ nineSlice2_4_20 ++ nineSlice2_4_21 ++ nineSlice2_4_22 ++ nineSlice2_4_23
theorem nineSearch2_4 : pairTables nineCode 2 4=nineTables2_4 := by
  rw [pairTables_insertionFilter nineCode 2 4 0 [1,3,5,6,7,8] (by decide) (by decide)]
  have hl : ([1,3,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 2 4 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 2 4 0 ((([1,3,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch2_4_0, nineSliceSearch2_4_1, nineSliceSearch2_4_2, nineSliceSearch2_4_3, nineSliceSearch2_4_4, nineSliceSearch2_4_5, nineSliceSearch2_4_6, nineSliceSearch2_4_7, nineSliceSearch2_4_8, nineSliceSearch2_4_9, nineSliceSearch2_4_10, nineSliceSearch2_4_11, nineSliceSearch2_4_12, nineSliceSearch2_4_13, nineSliceSearch2_4_14, nineSliceSearch2_4_15, nineSliceSearch2_4_16, nineSliceSearch2_4_17, nineSliceSearch2_4_18, nineSliceSearch2_4_19, nineSliceSearch2_4_20, nineSliceSearch2_4_21, nineSliceSearch2_4_22, nineSliceSearch2_4_23,List.append_nil]
  simp only [nineTables2_4,List.append_assoc]

end ExactPath.TipGap.Finite
