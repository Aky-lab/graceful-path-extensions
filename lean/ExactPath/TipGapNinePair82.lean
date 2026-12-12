import ExactPath.TipGapNineSlices82
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables8_2 : List (List (Fin 9)) := nineSlice8_2_0 ++ nineSlice8_2_1 ++ nineSlice8_2_2 ++ nineSlice8_2_3 ++ nineSlice8_2_4 ++ nineSlice8_2_5 ++ nineSlice8_2_6 ++ nineSlice8_2_7 ++ nineSlice8_2_8 ++ nineSlice8_2_9 ++ nineSlice8_2_10 ++ nineSlice8_2_11 ++ nineSlice8_2_12 ++ nineSlice8_2_13 ++ nineSlice8_2_14 ++ nineSlice8_2_15 ++ nineSlice8_2_16 ++ nineSlice8_2_17 ++ nineSlice8_2_18 ++ nineSlice8_2_19 ++ nineSlice8_2_20 ++ nineSlice8_2_21 ++ nineSlice8_2_22 ++ nineSlice8_2_23
theorem nineSearch8_2 : pairTables nineCode 8 2=nineTables8_2 := by
  rw [pairTables_insertionFilter nineCode 8 2 0 [1,3,4,5,6,7] (by decide) (by decide)]
  have hl : ([1,3,4,5,6,7] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 8 2 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 8 2 0 ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch8_2_0, nineSliceSearch8_2_1, nineSliceSearch8_2_2, nineSliceSearch8_2_3, nineSliceSearch8_2_4, nineSliceSearch8_2_5, nineSliceSearch8_2_6, nineSliceSearch8_2_7, nineSliceSearch8_2_8, nineSliceSearch8_2_9, nineSliceSearch8_2_10, nineSliceSearch8_2_11, nineSliceSearch8_2_12, nineSliceSearch8_2_13, nineSliceSearch8_2_14, nineSliceSearch8_2_15, nineSliceSearch8_2_16, nineSliceSearch8_2_17, nineSliceSearch8_2_18, nineSliceSearch8_2_19, nineSliceSearch8_2_20, nineSliceSearch8_2_21, nineSliceSearch8_2_22, nineSliceSearch8_2_23,List.append_nil]
  simp only [nineTables8_2,List.append_assoc]

end ExactPath.TipGap.Finite
