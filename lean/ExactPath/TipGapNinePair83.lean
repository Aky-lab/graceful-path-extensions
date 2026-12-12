import ExactPath.TipGapNineSlices83
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables8_3 : List (List (Fin 9)) := nineSlice8_3_0 ++ nineSlice8_3_1 ++ nineSlice8_3_2 ++ nineSlice8_3_3 ++ nineSlice8_3_4 ++ nineSlice8_3_5 ++ nineSlice8_3_6 ++ nineSlice8_3_7 ++ nineSlice8_3_8 ++ nineSlice8_3_9 ++ nineSlice8_3_10 ++ nineSlice8_3_11 ++ nineSlice8_3_12 ++ nineSlice8_3_13 ++ nineSlice8_3_14 ++ nineSlice8_3_15 ++ nineSlice8_3_16 ++ nineSlice8_3_17 ++ nineSlice8_3_18 ++ nineSlice8_3_19 ++ nineSlice8_3_20 ++ nineSlice8_3_21 ++ nineSlice8_3_22 ++ nineSlice8_3_23
theorem nineSearch8_3 : pairTables nineCode 8 3=nineTables8_3 := by
  rw [pairTables_insertionFilter nineCode 8 3 0 [1,2,4,5,6,7] (by decide) (by decide)]
  have hl : ([1,2,4,5,6,7] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 8 3 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 8 3 0 ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch8_3_0, nineSliceSearch8_3_1, nineSliceSearch8_3_2, nineSliceSearch8_3_3, nineSliceSearch8_3_4, nineSliceSearch8_3_5, nineSliceSearch8_3_6, nineSliceSearch8_3_7, nineSliceSearch8_3_8, nineSliceSearch8_3_9, nineSliceSearch8_3_10, nineSliceSearch8_3_11, nineSliceSearch8_3_12, nineSliceSearch8_3_13, nineSliceSearch8_3_14, nineSliceSearch8_3_15, nineSliceSearch8_3_16, nineSliceSearch8_3_17, nineSliceSearch8_3_18, nineSliceSearch8_3_19, nineSliceSearch8_3_20, nineSliceSearch8_3_21, nineSliceSearch8_3_22, nineSliceSearch8_3_23,List.append_nil]
  simp only [nineTables8_3,List.append_assoc]

end ExactPath.TipGap.Finite
