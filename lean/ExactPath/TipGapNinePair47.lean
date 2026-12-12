import ExactPath.TipGapNineSlices47
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables4_7 : List (List (Fin 9)) := nineSlice4_7_0 ++ nineSlice4_7_1 ++ nineSlice4_7_2 ++ nineSlice4_7_3 ++ nineSlice4_7_4 ++ nineSlice4_7_5 ++ nineSlice4_7_6 ++ nineSlice4_7_7 ++ nineSlice4_7_8 ++ nineSlice4_7_9 ++ nineSlice4_7_10 ++ nineSlice4_7_11 ++ nineSlice4_7_12 ++ nineSlice4_7_13 ++ nineSlice4_7_14 ++ nineSlice4_7_15 ++ nineSlice4_7_16 ++ nineSlice4_7_17 ++ nineSlice4_7_18 ++ nineSlice4_7_19 ++ nineSlice4_7_20 ++ nineSlice4_7_21 ++ nineSlice4_7_22 ++ nineSlice4_7_23
theorem nineSearch4_7 : pairTables nineCode 4 7=nineTables4_7 := by
  rw [pairTables_insertionFilter nineCode 4 7 0 [1,2,3,5,6,8] (by decide) (by decide)]
  have hl : ([1,2,3,5,6,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 4 7 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 4 7 0 ((([1,2,3,5,6,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch4_7_0, nineSliceSearch4_7_1, nineSliceSearch4_7_2, nineSliceSearch4_7_3, nineSliceSearch4_7_4, nineSliceSearch4_7_5, nineSliceSearch4_7_6, nineSliceSearch4_7_7, nineSliceSearch4_7_8, nineSliceSearch4_7_9, nineSliceSearch4_7_10, nineSliceSearch4_7_11, nineSliceSearch4_7_12, nineSliceSearch4_7_13, nineSliceSearch4_7_14, nineSliceSearch4_7_15, nineSliceSearch4_7_16, nineSliceSearch4_7_17, nineSliceSearch4_7_18, nineSliceSearch4_7_19, nineSliceSearch4_7_20, nineSliceSearch4_7_21, nineSliceSearch4_7_22, nineSliceSearch4_7_23,List.append_nil]
  simp only [nineTables4_7,List.append_assoc]

end ExactPath.TipGap.Finite
