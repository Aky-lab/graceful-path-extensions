import ExactPath.TipGapNineSlices35
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables3_5 : List (List (Fin 9)) := nineSlice3_5_0 ++ nineSlice3_5_1 ++ nineSlice3_5_2 ++ nineSlice3_5_3 ++ nineSlice3_5_4 ++ nineSlice3_5_5 ++ nineSlice3_5_6 ++ nineSlice3_5_7 ++ nineSlice3_5_8 ++ nineSlice3_5_9 ++ nineSlice3_5_10 ++ nineSlice3_5_11 ++ nineSlice3_5_12 ++ nineSlice3_5_13 ++ nineSlice3_5_14 ++ nineSlice3_5_15 ++ nineSlice3_5_16 ++ nineSlice3_5_17 ++ nineSlice3_5_18 ++ nineSlice3_5_19 ++ nineSlice3_5_20 ++ nineSlice3_5_21 ++ nineSlice3_5_22 ++ nineSlice3_5_23
theorem nineSearch3_5 : pairTables nineCode 3 5=nineTables3_5 := by
  rw [pairTables_insertionFilter nineCode 3 5 0 [1,2,4,6,7,8] (by decide) (by decide)]
  have hl : ([1,2,4,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 3 5 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 3 5 0 ((([1,2,4,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch3_5_0, nineSliceSearch3_5_1, nineSliceSearch3_5_2, nineSliceSearch3_5_3, nineSliceSearch3_5_4, nineSliceSearch3_5_5, nineSliceSearch3_5_6, nineSliceSearch3_5_7, nineSliceSearch3_5_8, nineSliceSearch3_5_9, nineSliceSearch3_5_10, nineSliceSearch3_5_11, nineSliceSearch3_5_12, nineSliceSearch3_5_13, nineSliceSearch3_5_14, nineSliceSearch3_5_15, nineSliceSearch3_5_16, nineSliceSearch3_5_17, nineSliceSearch3_5_18, nineSliceSearch3_5_19, nineSliceSearch3_5_20, nineSliceSearch3_5_21, nineSliceSearch3_5_22, nineSliceSearch3_5_23,List.append_nil]
  simp only [nineTables3_5,List.append_assoc]

end ExactPath.TipGap.Finite
