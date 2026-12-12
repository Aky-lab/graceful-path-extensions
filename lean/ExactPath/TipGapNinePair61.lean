import ExactPath.TipGapNineSlices61
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables6_1 : List (List (Fin 9)) := nineSlice6_1_0 ++ nineSlice6_1_1 ++ nineSlice6_1_2 ++ nineSlice6_1_3 ++ nineSlice6_1_4 ++ nineSlice6_1_5 ++ nineSlice6_1_6 ++ nineSlice6_1_7 ++ nineSlice6_1_8 ++ nineSlice6_1_9 ++ nineSlice6_1_10 ++ nineSlice6_1_11 ++ nineSlice6_1_12 ++ nineSlice6_1_13 ++ nineSlice6_1_14 ++ nineSlice6_1_15 ++ nineSlice6_1_16 ++ nineSlice6_1_17 ++ nineSlice6_1_18 ++ nineSlice6_1_19 ++ nineSlice6_1_20 ++ nineSlice6_1_21 ++ nineSlice6_1_22 ++ nineSlice6_1_23
theorem nineSearch6_1 : pairTables nineCode 6 1=nineTables6_1 := by
  rw [pairTables_insertionFilter nineCode 6 1 0 [2,3,4,5,7,8] (by decide) (by decide)]
  have hl : ([2,3,4,5,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 6 1 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 6 1 0 ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch6_1_0, nineSliceSearch6_1_1, nineSliceSearch6_1_2, nineSliceSearch6_1_3, nineSliceSearch6_1_4, nineSliceSearch6_1_5, nineSliceSearch6_1_6, nineSliceSearch6_1_7, nineSliceSearch6_1_8, nineSliceSearch6_1_9, nineSliceSearch6_1_10, nineSliceSearch6_1_11, nineSliceSearch6_1_12, nineSliceSearch6_1_13, nineSliceSearch6_1_14, nineSliceSearch6_1_15, nineSliceSearch6_1_16, nineSliceSearch6_1_17, nineSliceSearch6_1_18, nineSliceSearch6_1_19, nineSliceSearch6_1_20, nineSliceSearch6_1_21, nineSliceSearch6_1_22, nineSliceSearch6_1_23,List.append_nil]
  simp only [nineTables6_1,List.append_assoc]

end ExactPath.TipGap.Finite
