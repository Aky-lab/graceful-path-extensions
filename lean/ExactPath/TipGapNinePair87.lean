import ExactPath.TipGapNineSlices87
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables8_7 : List (List (Fin 9)) := nineSlice8_7_0 ++ nineSlice8_7_1 ++ nineSlice8_7_2 ++ nineSlice8_7_3 ++ nineSlice8_7_4 ++ nineSlice8_7_5 ++ nineSlice8_7_6 ++ nineSlice8_7_7 ++ nineSlice8_7_8 ++ nineSlice8_7_9 ++ nineSlice8_7_10 ++ nineSlice8_7_11 ++ nineSlice8_7_12 ++ nineSlice8_7_13 ++ nineSlice8_7_14 ++ nineSlice8_7_15 ++ nineSlice8_7_16 ++ nineSlice8_7_17 ++ nineSlice8_7_18 ++ nineSlice8_7_19 ++ nineSlice8_7_20 ++ nineSlice8_7_21 ++ nineSlice8_7_22 ++ nineSlice8_7_23
theorem nineSearch8_7 : pairTables nineCode 8 7=nineTables8_7 := by
  rw [pairTables_insertionFilter nineCode 8 7 0 [1,2,3,4,5,6] (by decide) (by decide)]
  have hl : ([1,2,3,4,5,6] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 8 7 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 8 7 0 ((([1,2,3,4,5,6] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch8_7_0, nineSliceSearch8_7_1, nineSliceSearch8_7_2, nineSliceSearch8_7_3, nineSliceSearch8_7_4, nineSliceSearch8_7_5, nineSliceSearch8_7_6, nineSliceSearch8_7_7, nineSliceSearch8_7_8, nineSliceSearch8_7_9, nineSliceSearch8_7_10, nineSliceSearch8_7_11, nineSliceSearch8_7_12, nineSliceSearch8_7_13, nineSliceSearch8_7_14, nineSliceSearch8_7_15, nineSliceSearch8_7_16, nineSliceSearch8_7_17, nineSliceSearch8_7_18, nineSliceSearch8_7_19, nineSliceSearch8_7_20, nineSliceSearch8_7_21, nineSliceSearch8_7_22, nineSliceSearch8_7_23,List.append_nil]
  simp only [nineTables8_7,List.append_assoc]

end ExactPath.TipGap.Finite
