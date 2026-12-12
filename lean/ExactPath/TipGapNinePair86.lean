import ExactPath.TipGapNineSlices86
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables8_6 : List (List (Fin 9)) := nineSlice8_6_0 ++ nineSlice8_6_1 ++ nineSlice8_6_2 ++ nineSlice8_6_3 ++ nineSlice8_6_4 ++ nineSlice8_6_5 ++ nineSlice8_6_6 ++ nineSlice8_6_7 ++ nineSlice8_6_8 ++ nineSlice8_6_9 ++ nineSlice8_6_10 ++ nineSlice8_6_11 ++ nineSlice8_6_12 ++ nineSlice8_6_13 ++ nineSlice8_6_14 ++ nineSlice8_6_15 ++ nineSlice8_6_16 ++ nineSlice8_6_17 ++ nineSlice8_6_18 ++ nineSlice8_6_19 ++ nineSlice8_6_20 ++ nineSlice8_6_21 ++ nineSlice8_6_22 ++ nineSlice8_6_23
theorem nineSearch8_6 : pairTables nineCode 8 6=nineTables8_6 := by
  rw [pairTables_insertionFilter nineCode 8 6 0 [1,2,3,4,5,7] (by decide) (by decide)]
  have hl : ([1,2,3,4,5,7] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 8 6 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 8 6 0 ((([1,2,3,4,5,7] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch8_6_0, nineSliceSearch8_6_1, nineSliceSearch8_6_2, nineSliceSearch8_6_3, nineSliceSearch8_6_4, nineSliceSearch8_6_5, nineSliceSearch8_6_6, nineSliceSearch8_6_7, nineSliceSearch8_6_8, nineSliceSearch8_6_9, nineSliceSearch8_6_10, nineSliceSearch8_6_11, nineSliceSearch8_6_12, nineSliceSearch8_6_13, nineSliceSearch8_6_14, nineSliceSearch8_6_15, nineSliceSearch8_6_16, nineSliceSearch8_6_17, nineSliceSearch8_6_18, nineSliceSearch8_6_19, nineSliceSearch8_6_20, nineSliceSearch8_6_21, nineSliceSearch8_6_22, nineSliceSearch8_6_23,List.append_nil]
  simp only [nineTables8_6,List.append_assoc]

end ExactPath.TipGap.Finite
