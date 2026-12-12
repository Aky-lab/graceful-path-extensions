import ExactPath.TipGapNineSlices36
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables3_6 : List (List (Fin 9)) := nineSlice3_6_0 ++ nineSlice3_6_1 ++ nineSlice3_6_2 ++ nineSlice3_6_3 ++ nineSlice3_6_4 ++ nineSlice3_6_5 ++ nineSlice3_6_6 ++ nineSlice3_6_7 ++ nineSlice3_6_8 ++ nineSlice3_6_9 ++ nineSlice3_6_10 ++ nineSlice3_6_11 ++ nineSlice3_6_12 ++ nineSlice3_6_13 ++ nineSlice3_6_14 ++ nineSlice3_6_15 ++ nineSlice3_6_16 ++ nineSlice3_6_17 ++ nineSlice3_6_18 ++ nineSlice3_6_19 ++ nineSlice3_6_20 ++ nineSlice3_6_21 ++ nineSlice3_6_22 ++ nineSlice3_6_23
theorem nineSearch3_6 : pairTables nineCode 3 6=nineTables3_6 := by
  rw [pairTables_insertionFilter nineCode 3 6 0 [1,2,4,5,7,8] (by decide) (by decide)]
  have hl : ([1,2,4,5,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 3 6 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 3 6 0 ((([1,2,4,5,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch3_6_0, nineSliceSearch3_6_1, nineSliceSearch3_6_2, nineSliceSearch3_6_3, nineSliceSearch3_6_4, nineSliceSearch3_6_5, nineSliceSearch3_6_6, nineSliceSearch3_6_7, nineSliceSearch3_6_8, nineSliceSearch3_6_9, nineSliceSearch3_6_10, nineSliceSearch3_6_11, nineSliceSearch3_6_12, nineSliceSearch3_6_13, nineSliceSearch3_6_14, nineSliceSearch3_6_15, nineSliceSearch3_6_16, nineSliceSearch3_6_17, nineSliceSearch3_6_18, nineSliceSearch3_6_19, nineSliceSearch3_6_20, nineSliceSearch3_6_21, nineSliceSearch3_6_22, nineSliceSearch3_6_23,List.append_nil]
  simp only [nineTables3_6,List.append_assoc]

end ExactPath.TipGap.Finite
