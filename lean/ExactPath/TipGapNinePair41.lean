import ExactPath.TipGapNineSlices41
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables4_1 : List (List (Fin 9)) := nineSlice4_1_0 ++ nineSlice4_1_1 ++ nineSlice4_1_2 ++ nineSlice4_1_3 ++ nineSlice4_1_4 ++ nineSlice4_1_5 ++ nineSlice4_1_6 ++ nineSlice4_1_7 ++ nineSlice4_1_8 ++ nineSlice4_1_9 ++ nineSlice4_1_10 ++ nineSlice4_1_11 ++ nineSlice4_1_12 ++ nineSlice4_1_13 ++ nineSlice4_1_14 ++ nineSlice4_1_15 ++ nineSlice4_1_16 ++ nineSlice4_1_17 ++ nineSlice4_1_18 ++ nineSlice4_1_19 ++ nineSlice4_1_20 ++ nineSlice4_1_21 ++ nineSlice4_1_22 ++ nineSlice4_1_23
theorem nineSearch4_1 : pairTables nineCode 4 1=nineTables4_1 := by
  rw [pairTables_insertionFilter nineCode 4 1 0 [2,3,5,6,7,8] (by decide) (by decide)]
  have hl : ([2,3,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 4 1 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 4 1 0 ((([2,3,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch4_1_0, nineSliceSearch4_1_1, nineSliceSearch4_1_2, nineSliceSearch4_1_3, nineSliceSearch4_1_4, nineSliceSearch4_1_5, nineSliceSearch4_1_6, nineSliceSearch4_1_7, nineSliceSearch4_1_8, nineSliceSearch4_1_9, nineSliceSearch4_1_10, nineSliceSearch4_1_11, nineSliceSearch4_1_12, nineSliceSearch4_1_13, nineSliceSearch4_1_14, nineSliceSearch4_1_15, nineSliceSearch4_1_16, nineSliceSearch4_1_17, nineSliceSearch4_1_18, nineSliceSearch4_1_19, nineSliceSearch4_1_20, nineSliceSearch4_1_21, nineSliceSearch4_1_22, nineSliceSearch4_1_23,List.append_nil]
  simp only [nineTables4_1,List.append_assoc]

end ExactPath.TipGap.Finite
