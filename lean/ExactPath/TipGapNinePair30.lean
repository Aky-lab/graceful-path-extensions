import ExactPath.TipGapNineSlices30
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables3_0 : List (List (Fin 9)) := nineSlice3_0_0 ++ nineSlice3_0_1 ++ nineSlice3_0_2 ++ nineSlice3_0_3 ++ nineSlice3_0_4 ++ nineSlice3_0_5 ++ nineSlice3_0_6 ++ nineSlice3_0_7 ++ nineSlice3_0_8 ++ nineSlice3_0_9 ++ nineSlice3_0_10 ++ nineSlice3_0_11 ++ nineSlice3_0_12 ++ nineSlice3_0_13 ++ nineSlice3_0_14 ++ nineSlice3_0_15 ++ nineSlice3_0_16 ++ nineSlice3_0_17 ++ nineSlice3_0_18 ++ nineSlice3_0_19 ++ nineSlice3_0_20 ++ nineSlice3_0_21 ++ nineSlice3_0_22 ++ nineSlice3_0_23
theorem nineSearch3_0 : pairTables nineCode 3 0=nineTables3_0 := by
  rw [pairTables_insertionFilter nineCode 3 0 1 [2,4,5,6,7,8] (by decide) (by decide)]
  have hl : ([2,4,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 3 0 1 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 3 0 1 ((([2,4,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch3_0_0, nineSliceSearch3_0_1, nineSliceSearch3_0_2, nineSliceSearch3_0_3, nineSliceSearch3_0_4, nineSliceSearch3_0_5, nineSliceSearch3_0_6, nineSliceSearch3_0_7, nineSliceSearch3_0_8, nineSliceSearch3_0_9, nineSliceSearch3_0_10, nineSliceSearch3_0_11, nineSliceSearch3_0_12, nineSliceSearch3_0_13, nineSliceSearch3_0_14, nineSliceSearch3_0_15, nineSliceSearch3_0_16, nineSliceSearch3_0_17, nineSliceSearch3_0_18, nineSliceSearch3_0_19, nineSliceSearch3_0_20, nineSliceSearch3_0_21, nineSliceSearch3_0_22, nineSliceSearch3_0_23,List.append_nil]
  simp only [nineTables3_0,List.append_assoc]

end ExactPath.TipGap.Finite
