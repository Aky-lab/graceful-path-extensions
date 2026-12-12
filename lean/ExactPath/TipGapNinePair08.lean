import ExactPath.TipGapNineSlices08
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables0_8 : List (List (Fin 9)) := nineSlice0_8_0 ++ nineSlice0_8_1 ++ nineSlice0_8_2 ++ nineSlice0_8_3 ++ nineSlice0_8_4 ++ nineSlice0_8_5 ++ nineSlice0_8_6 ++ nineSlice0_8_7 ++ nineSlice0_8_8 ++ nineSlice0_8_9 ++ nineSlice0_8_10 ++ nineSlice0_8_11 ++ nineSlice0_8_12 ++ nineSlice0_8_13 ++ nineSlice0_8_14 ++ nineSlice0_8_15 ++ nineSlice0_8_16 ++ nineSlice0_8_17 ++ nineSlice0_8_18 ++ nineSlice0_8_19 ++ nineSlice0_8_20 ++ nineSlice0_8_21 ++ nineSlice0_8_22 ++ nineSlice0_8_23
theorem nineSearch0_8 : pairTables nineCode 0 8=nineTables0_8 := by
  rw [pairTables_insertionFilter nineCode 0 8 1 [2,3,4,5,6,7] (by decide) (by decide)]
  have hl : ([2,3,4,5,6,7] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 0 8 1 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 0 8 1 ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch0_8_0, nineSliceSearch0_8_1, nineSliceSearch0_8_2, nineSliceSearch0_8_3, nineSliceSearch0_8_4, nineSliceSearch0_8_5, nineSliceSearch0_8_6, nineSliceSearch0_8_7, nineSliceSearch0_8_8, nineSliceSearch0_8_9, nineSliceSearch0_8_10, nineSliceSearch0_8_11, nineSliceSearch0_8_12, nineSliceSearch0_8_13, nineSliceSearch0_8_14, nineSliceSearch0_8_15, nineSliceSearch0_8_16, nineSliceSearch0_8_17, nineSliceSearch0_8_18, nineSliceSearch0_8_19, nineSliceSearch0_8_20, nineSliceSearch0_8_21, nineSliceSearch0_8_22, nineSliceSearch0_8_23,List.append_nil]
  simp only [nineTables0_8,List.append_assoc]

end ExactPath.TipGap.Finite
