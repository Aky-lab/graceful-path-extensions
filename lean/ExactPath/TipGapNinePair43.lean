import ExactPath.TipGapNineSlices43
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables4_3 : List (List (Fin 9)) := nineSlice4_3_0 ++ nineSlice4_3_1 ++ nineSlice4_3_2 ++ nineSlice4_3_3 ++ nineSlice4_3_4 ++ nineSlice4_3_5 ++ nineSlice4_3_6 ++ nineSlice4_3_7 ++ nineSlice4_3_8 ++ nineSlice4_3_9 ++ nineSlice4_3_10 ++ nineSlice4_3_11 ++ nineSlice4_3_12 ++ nineSlice4_3_13 ++ nineSlice4_3_14 ++ nineSlice4_3_15 ++ nineSlice4_3_16 ++ nineSlice4_3_17 ++ nineSlice4_3_18 ++ nineSlice4_3_19 ++ nineSlice4_3_20 ++ nineSlice4_3_21 ++ nineSlice4_3_22 ++ nineSlice4_3_23
theorem nineSearch4_3 : pairTables nineCode 4 3=nineTables4_3 := by
  rw [pairTables_insertionFilter nineCode 4 3 0 [1,2,5,6,7,8] (by decide) (by decide)]
  have hl : ([1,2,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 4 3 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 4 3 0 ((([1,2,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch4_3_0, nineSliceSearch4_3_1, nineSliceSearch4_3_2, nineSliceSearch4_3_3, nineSliceSearch4_3_4, nineSliceSearch4_3_5, nineSliceSearch4_3_6, nineSliceSearch4_3_7, nineSliceSearch4_3_8, nineSliceSearch4_3_9, nineSliceSearch4_3_10, nineSliceSearch4_3_11, nineSliceSearch4_3_12, nineSliceSearch4_3_13, nineSliceSearch4_3_14, nineSliceSearch4_3_15, nineSliceSearch4_3_16, nineSliceSearch4_3_17, nineSliceSearch4_3_18, nineSliceSearch4_3_19, nineSliceSearch4_3_20, nineSliceSearch4_3_21, nineSliceSearch4_3_22, nineSliceSearch4_3_23,List.append_nil]
  simp only [nineTables4_3,List.append_assoc]

end ExactPath.TipGap.Finite
