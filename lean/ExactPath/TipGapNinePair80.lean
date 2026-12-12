import ExactPath.TipGapNineSlices80
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables8_0 : List (List (Fin 9)) := nineSlice8_0_0 ++ nineSlice8_0_1 ++ nineSlice8_0_2 ++ nineSlice8_0_3 ++ nineSlice8_0_4 ++ nineSlice8_0_5 ++ nineSlice8_0_6 ++ nineSlice8_0_7 ++ nineSlice8_0_8 ++ nineSlice8_0_9 ++ nineSlice8_0_10 ++ nineSlice8_0_11 ++ nineSlice8_0_12 ++ nineSlice8_0_13 ++ nineSlice8_0_14 ++ nineSlice8_0_15 ++ nineSlice8_0_16 ++ nineSlice8_0_17 ++ nineSlice8_0_18 ++ nineSlice8_0_19 ++ nineSlice8_0_20 ++ nineSlice8_0_21 ++ nineSlice8_0_22 ++ nineSlice8_0_23
theorem nineSearch8_0 : pairTables nineCode 8 0=nineTables8_0 := by
  rw [pairTables_insertionFilter nineCode 8 0 1 [2,3,4,5,6,7] (by decide) (by decide)]
  have hl : ([2,3,4,5,6,7] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 8 0 1 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 8 0 1 ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch8_0_0, nineSliceSearch8_0_1, nineSliceSearch8_0_2, nineSliceSearch8_0_3, nineSliceSearch8_0_4, nineSliceSearch8_0_5, nineSliceSearch8_0_6, nineSliceSearch8_0_7, nineSliceSearch8_0_8, nineSliceSearch8_0_9, nineSliceSearch8_0_10, nineSliceSearch8_0_11, nineSliceSearch8_0_12, nineSliceSearch8_0_13, nineSliceSearch8_0_14, nineSliceSearch8_0_15, nineSliceSearch8_0_16, nineSliceSearch8_0_17, nineSliceSearch8_0_18, nineSliceSearch8_0_19, nineSliceSearch8_0_20, nineSliceSearch8_0_21, nineSliceSearch8_0_22, nineSliceSearch8_0_23,List.append_nil]
  simp only [nineTables8_0,List.append_assoc]

end ExactPath.TipGap.Finite
