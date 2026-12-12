import ExactPath.TipGapNineSlices42
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables4_2 : List (List (Fin 9)) := nineSlice4_2_0 ++ nineSlice4_2_1 ++ nineSlice4_2_2 ++ nineSlice4_2_3 ++ nineSlice4_2_4 ++ nineSlice4_2_5 ++ nineSlice4_2_6 ++ nineSlice4_2_7 ++ nineSlice4_2_8 ++ nineSlice4_2_9 ++ nineSlice4_2_10 ++ nineSlice4_2_11 ++ nineSlice4_2_12 ++ nineSlice4_2_13 ++ nineSlice4_2_14 ++ nineSlice4_2_15 ++ nineSlice4_2_16 ++ nineSlice4_2_17 ++ nineSlice4_2_18 ++ nineSlice4_2_19 ++ nineSlice4_2_20 ++ nineSlice4_2_21 ++ nineSlice4_2_22 ++ nineSlice4_2_23
theorem nineSearch4_2 : pairTables nineCode 4 2=nineTables4_2 := by
  rw [pairTables_insertionFilter nineCode 4 2 0 [1,3,5,6,7,8] (by decide) (by decide)]
  have hl : ([1,3,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 4 2 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 4 2 0 ((([1,3,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch4_2_0, nineSliceSearch4_2_1, nineSliceSearch4_2_2, nineSliceSearch4_2_3, nineSliceSearch4_2_4, nineSliceSearch4_2_5, nineSliceSearch4_2_6, nineSliceSearch4_2_7, nineSliceSearch4_2_8, nineSliceSearch4_2_9, nineSliceSearch4_2_10, nineSliceSearch4_2_11, nineSliceSearch4_2_12, nineSliceSearch4_2_13, nineSliceSearch4_2_14, nineSliceSearch4_2_15, nineSliceSearch4_2_16, nineSliceSearch4_2_17, nineSliceSearch4_2_18, nineSliceSearch4_2_19, nineSliceSearch4_2_20, nineSliceSearch4_2_21, nineSliceSearch4_2_22, nineSliceSearch4_2_23,List.append_nil]
  simp only [nineTables4_2,List.append_assoc]

end ExactPath.TipGap.Finite
