import ExactPath.TipGapNineSlices60
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables6_0 : List (List (Fin 9)) := nineSlice6_0_0 ++ nineSlice6_0_1 ++ nineSlice6_0_2 ++ nineSlice6_0_3 ++ nineSlice6_0_4 ++ nineSlice6_0_5 ++ nineSlice6_0_6 ++ nineSlice6_0_7 ++ nineSlice6_0_8 ++ nineSlice6_0_9 ++ nineSlice6_0_10 ++ nineSlice6_0_11 ++ nineSlice6_0_12 ++ nineSlice6_0_13 ++ nineSlice6_0_14 ++ nineSlice6_0_15 ++ nineSlice6_0_16 ++ nineSlice6_0_17 ++ nineSlice6_0_18 ++ nineSlice6_0_19 ++ nineSlice6_0_20 ++ nineSlice6_0_21 ++ nineSlice6_0_22 ++ nineSlice6_0_23
theorem nineSearch6_0 : pairTables nineCode 6 0=nineTables6_0 := by
  rw [pairTables_insertionFilter nineCode 6 0 1 [2,3,4,5,7,8] (by decide) (by decide)]
  have hl : ([2,3,4,5,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 6 0 1 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 6 0 1 ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch6_0_0, nineSliceSearch6_0_1, nineSliceSearch6_0_2, nineSliceSearch6_0_3, nineSliceSearch6_0_4, nineSliceSearch6_0_5, nineSliceSearch6_0_6, nineSliceSearch6_0_7, nineSliceSearch6_0_8, nineSliceSearch6_0_9, nineSliceSearch6_0_10, nineSliceSearch6_0_11, nineSliceSearch6_0_12, nineSliceSearch6_0_13, nineSliceSearch6_0_14, nineSliceSearch6_0_15, nineSliceSearch6_0_16, nineSliceSearch6_0_17, nineSliceSearch6_0_18, nineSliceSearch6_0_19, nineSliceSearch6_0_20, nineSliceSearch6_0_21, nineSliceSearch6_0_22, nineSliceSearch6_0_23,List.append_nil]
  simp only [nineTables6_0,List.append_assoc]

end ExactPath.TipGap.Finite
