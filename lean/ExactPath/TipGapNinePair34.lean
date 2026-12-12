import ExactPath.TipGapNineSlices34
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables3_4 : List (List (Fin 9)) := nineSlice3_4_0 ++ nineSlice3_4_1 ++ nineSlice3_4_2 ++ nineSlice3_4_3 ++ nineSlice3_4_4 ++ nineSlice3_4_5 ++ nineSlice3_4_6 ++ nineSlice3_4_7 ++ nineSlice3_4_8 ++ nineSlice3_4_9 ++ nineSlice3_4_10 ++ nineSlice3_4_11 ++ nineSlice3_4_12 ++ nineSlice3_4_13 ++ nineSlice3_4_14 ++ nineSlice3_4_15 ++ nineSlice3_4_16 ++ nineSlice3_4_17 ++ nineSlice3_4_18 ++ nineSlice3_4_19 ++ nineSlice3_4_20 ++ nineSlice3_4_21 ++ nineSlice3_4_22 ++ nineSlice3_4_23
theorem nineSearch3_4 : pairTables nineCode 3 4=nineTables3_4 := by
  rw [pairTables_insertionFilter nineCode 3 4 0 [1,2,5,6,7,8] (by decide) (by decide)]
  have hl : ([1,2,5,6,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 3 4 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 3 4 0 ((([1,2,5,6,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch3_4_0, nineSliceSearch3_4_1, nineSliceSearch3_4_2, nineSliceSearch3_4_3, nineSliceSearch3_4_4, nineSliceSearch3_4_5, nineSliceSearch3_4_6, nineSliceSearch3_4_7, nineSliceSearch3_4_8, nineSliceSearch3_4_9, nineSliceSearch3_4_10, nineSliceSearch3_4_11, nineSliceSearch3_4_12, nineSliceSearch3_4_13, nineSliceSearch3_4_14, nineSliceSearch3_4_15, nineSliceSearch3_4_16, nineSliceSearch3_4_17, nineSliceSearch3_4_18, nineSliceSearch3_4_19, nineSliceSearch3_4_20, nineSliceSearch3_4_21, nineSliceSearch3_4_22, nineSliceSearch3_4_23,List.append_nil]
  simp only [nineTables3_4,List.append_assoc]

end ExactPath.TipGap.Finite
