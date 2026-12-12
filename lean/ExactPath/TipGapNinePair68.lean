import ExactPath.TipGapNineSlices68
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables6_8 : List (List (Fin 9)) := nineSlice6_8_0 ++ nineSlice6_8_1 ++ nineSlice6_8_2 ++ nineSlice6_8_3 ++ nineSlice6_8_4 ++ nineSlice6_8_5 ++ nineSlice6_8_6 ++ nineSlice6_8_7 ++ nineSlice6_8_8 ++ nineSlice6_8_9 ++ nineSlice6_8_10 ++ nineSlice6_8_11 ++ nineSlice6_8_12 ++ nineSlice6_8_13 ++ nineSlice6_8_14 ++ nineSlice6_8_15 ++ nineSlice6_8_16 ++ nineSlice6_8_17 ++ nineSlice6_8_18 ++ nineSlice6_8_19 ++ nineSlice6_8_20 ++ nineSlice6_8_21 ++ nineSlice6_8_22 ++ nineSlice6_8_23
theorem nineSearch6_8 : pairTables nineCode 6 8=nineTables6_8 := by
  rw [pairTables_insertionFilter nineCode 6 8 0 [1,2,3,4,5,7] (by decide) (by decide)]
  have hl : ([1,2,3,4,5,7] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 6 8 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 6 8 0 ((([1,2,3,4,5,7] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch6_8_0, nineSliceSearch6_8_1, nineSliceSearch6_8_2, nineSliceSearch6_8_3, nineSliceSearch6_8_4, nineSliceSearch6_8_5, nineSliceSearch6_8_6, nineSliceSearch6_8_7, nineSliceSearch6_8_8, nineSliceSearch6_8_9, nineSliceSearch6_8_10, nineSliceSearch6_8_11, nineSliceSearch6_8_12, nineSliceSearch6_8_13, nineSliceSearch6_8_14, nineSliceSearch6_8_15, nineSliceSearch6_8_16, nineSliceSearch6_8_17, nineSliceSearch6_8_18, nineSliceSearch6_8_19, nineSliceSearch6_8_20, nineSliceSearch6_8_21, nineSliceSearch6_8_22, nineSliceSearch6_8_23,List.append_nil]
  simp only [nineTables6_8,List.append_assoc]

end ExactPath.TipGap.Finite
