import ExactPath.TipGapNineSlices45
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables4_5 : List (List (Fin 9)) := nineSlice4_5_0 ++ nineSlice4_5_1 ++ nineSlice4_5_2 ++ nineSlice4_5_3 ++ nineSlice4_5_4 ++ nineSlice4_5_5 ++ nineSlice4_5_6 ++ nineSlice4_5_7 ++ nineSlice4_5_8 ++ nineSlice4_5_9 ++ nineSlice4_5_10 ++ nineSlice4_5_11 ++ nineSlice4_5_12 ++ nineSlice4_5_13 ++ nineSlice4_5_14 ++ nineSlice4_5_15 ++ nineSlice4_5_16 ++ nineSlice4_5_17 ++ nineSlice4_5_18 ++ nineSlice4_5_19 ++ nineSlice4_5_20 ++ nineSlice4_5_21 ++ nineSlice4_5_22 ++ nineSlice4_5_23
theorem nineSearch4_5 : pairTables nineCode 4 5=nineTables4_5 := by
  rw [pairTables_insertionFilter nineCode 4 5 0 [1,2,3,6,7,8] (by decide) (by decide)]
  have hl : ([1,2,3,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 4 5 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 4 5 0 ((([1,2,3,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch4_5_0, nineSliceSearch4_5_1, nineSliceSearch4_5_2, nineSliceSearch4_5_3, nineSliceSearch4_5_4, nineSliceSearch4_5_5, nineSliceSearch4_5_6, nineSliceSearch4_5_7, nineSliceSearch4_5_8, nineSliceSearch4_5_9, nineSliceSearch4_5_10, nineSliceSearch4_5_11, nineSliceSearch4_5_12, nineSliceSearch4_5_13, nineSliceSearch4_5_14, nineSliceSearch4_5_15, nineSliceSearch4_5_16, nineSliceSearch4_5_17, nineSliceSearch4_5_18, nineSliceSearch4_5_19, nineSliceSearch4_5_20, nineSliceSearch4_5_21, nineSliceSearch4_5_22, nineSliceSearch4_5_23,List.append_nil]
  simp only [nineTables4_5,List.append_assoc]

end ExactPath.TipGap.Finite
