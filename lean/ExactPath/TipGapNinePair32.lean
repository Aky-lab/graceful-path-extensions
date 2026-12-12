import ExactPath.TipGapNineSlices32
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables3_2 : List (List (Fin 9)) := nineSlice3_2_0 ++ nineSlice3_2_1 ++ nineSlice3_2_2 ++ nineSlice3_2_3 ++ nineSlice3_2_4 ++ nineSlice3_2_5 ++ nineSlice3_2_6 ++ nineSlice3_2_7 ++ nineSlice3_2_8 ++ nineSlice3_2_9 ++ nineSlice3_2_10 ++ nineSlice3_2_11 ++ nineSlice3_2_12 ++ nineSlice3_2_13 ++ nineSlice3_2_14 ++ nineSlice3_2_15 ++ nineSlice3_2_16 ++ nineSlice3_2_17 ++ nineSlice3_2_18 ++ nineSlice3_2_19 ++ nineSlice3_2_20 ++ nineSlice3_2_21 ++ nineSlice3_2_22 ++ nineSlice3_2_23
theorem nineSearch3_2 : pairTables nineCode 3 2=nineTables3_2 := by
  rw [pairTables_insertionFilter nineCode 3 2 0 [1,4,5,6,7,8] (by decide) (by decide)]
  have hl : ([1,4,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 3 2 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 3 2 0 ((([1,4,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch3_2_0, nineSliceSearch3_2_1, nineSliceSearch3_2_2, nineSliceSearch3_2_3, nineSliceSearch3_2_4, nineSliceSearch3_2_5, nineSliceSearch3_2_6, nineSliceSearch3_2_7, nineSliceSearch3_2_8, nineSliceSearch3_2_9, nineSliceSearch3_2_10, nineSliceSearch3_2_11, nineSliceSearch3_2_12, nineSliceSearch3_2_13, nineSliceSearch3_2_14, nineSliceSearch3_2_15, nineSliceSearch3_2_16, nineSliceSearch3_2_17, nineSliceSearch3_2_18, nineSliceSearch3_2_19, nineSliceSearch3_2_20, nineSliceSearch3_2_21, nineSliceSearch3_2_22, nineSliceSearch3_2_23,List.append_nil]
  simp only [nineTables3_2,List.append_assoc]

end ExactPath.TipGap.Finite
