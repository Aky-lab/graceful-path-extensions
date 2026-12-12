import ExactPath.TipGapNineSlices63
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables6_3 : List (List (Fin 9)) := nineSlice6_3_0 ++ nineSlice6_3_1 ++ nineSlice6_3_2 ++ nineSlice6_3_3 ++ nineSlice6_3_4 ++ nineSlice6_3_5 ++ nineSlice6_3_6 ++ nineSlice6_3_7 ++ nineSlice6_3_8 ++ nineSlice6_3_9 ++ nineSlice6_3_10 ++ nineSlice6_3_11 ++ nineSlice6_3_12 ++ nineSlice6_3_13 ++ nineSlice6_3_14 ++ nineSlice6_3_15 ++ nineSlice6_3_16 ++ nineSlice6_3_17 ++ nineSlice6_3_18 ++ nineSlice6_3_19 ++ nineSlice6_3_20 ++ nineSlice6_3_21 ++ nineSlice6_3_22 ++ nineSlice6_3_23
theorem nineSearch6_3 : pairTables nineCode 6 3=nineTables6_3 := by
  rw [pairTables_insertionFilter nineCode 6 3 0 [1,2,4,5,7,8] (by decide) (by decide)]
  have hl : ([1,2,4,5,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 6 3 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 6 3 0 ((([1,2,4,5,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch6_3_0, nineSliceSearch6_3_1, nineSliceSearch6_3_2, nineSliceSearch6_3_3, nineSliceSearch6_3_4, nineSliceSearch6_3_5, nineSliceSearch6_3_6, nineSliceSearch6_3_7, nineSliceSearch6_3_8, nineSliceSearch6_3_9, nineSliceSearch6_3_10, nineSliceSearch6_3_11, nineSliceSearch6_3_12, nineSliceSearch6_3_13, nineSliceSearch6_3_14, nineSliceSearch6_3_15, nineSliceSearch6_3_16, nineSliceSearch6_3_17, nineSliceSearch6_3_18, nineSliceSearch6_3_19, nineSliceSearch6_3_20, nineSliceSearch6_3_21, nineSliceSearch6_3_22, nineSliceSearch6_3_23,List.append_nil]
  simp only [nineTables6_3,List.append_assoc]

end ExactPath.TipGap.Finite
