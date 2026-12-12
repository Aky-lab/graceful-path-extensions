import ExactPath.TipGapNineSlices38
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables3_8 : List (List (Fin 9)) := nineSlice3_8_0 ++ nineSlice3_8_1 ++ nineSlice3_8_2 ++ nineSlice3_8_3 ++ nineSlice3_8_4 ++ nineSlice3_8_5 ++ nineSlice3_8_6 ++ nineSlice3_8_7 ++ nineSlice3_8_8 ++ nineSlice3_8_9 ++ nineSlice3_8_10 ++ nineSlice3_8_11 ++ nineSlice3_8_12 ++ nineSlice3_8_13 ++ nineSlice3_8_14 ++ nineSlice3_8_15 ++ nineSlice3_8_16 ++ nineSlice3_8_17 ++ nineSlice3_8_18 ++ nineSlice3_8_19 ++ nineSlice3_8_20 ++ nineSlice3_8_21 ++ nineSlice3_8_22 ++ nineSlice3_8_23
theorem nineSearch3_8 : pairTables nineCode 3 8=nineTables3_8 := by
  rw [pairTables_insertionFilter nineCode 3 8 0 [1,2,4,5,6,7] (by decide) (by decide)]
  have hl : ([1,2,4,5,6,7] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 3 8 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 3 8 0 ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch3_8_0, nineSliceSearch3_8_1, nineSliceSearch3_8_2, nineSliceSearch3_8_3, nineSliceSearch3_8_4, nineSliceSearch3_8_5, nineSliceSearch3_8_6, nineSliceSearch3_8_7, nineSliceSearch3_8_8, nineSliceSearch3_8_9, nineSliceSearch3_8_10, nineSliceSearch3_8_11, nineSliceSearch3_8_12, nineSliceSearch3_8_13, nineSliceSearch3_8_14, nineSliceSearch3_8_15, nineSliceSearch3_8_16, nineSliceSearch3_8_17, nineSliceSearch3_8_18, nineSliceSearch3_8_19, nineSliceSearch3_8_20, nineSliceSearch3_8_21, nineSliceSearch3_8_22, nineSliceSearch3_8_23,List.append_nil]
  simp only [nineTables3_8,List.append_assoc]

end ExactPath.TipGap.Finite
