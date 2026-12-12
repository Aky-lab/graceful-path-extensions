import ExactPath.TipGapNineSlices64
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineTables6_4 : List (List (Fin 9)) := nineSlice6_4_0 ++ nineSlice6_4_1 ++ nineSlice6_4_2 ++ nineSlice6_4_3 ++ nineSlice6_4_4 ++ nineSlice6_4_5 ++ nineSlice6_4_6 ++ nineSlice6_4_7 ++ nineSlice6_4_8 ++ nineSlice6_4_9 ++ nineSlice6_4_10 ++ nineSlice6_4_11 ++ nineSlice6_4_12 ++ nineSlice6_4_13 ++ nineSlice6_4_14 ++ nineSlice6_4_15 ++ nineSlice6_4_16 ++ nineSlice6_4_17 ++ nineSlice6_4_18 ++ nineSlice6_4_19 ++ nineSlice6_4_20 ++ nineSlice6_4_21 ++ nineSlice6_4_22 ++ nineSlice6_4_23
theorem nineSearch6_4 : pairTables nineCode 6 4=nineTables6_4 := by
  rw [pairTables_insertionFilter nineCode 6 4 0 [1,2,3,5,7,8] (by decide) (by decide)]
  have hl : ([1,2,3,5,7,8] : List (Fin 9)).permutations'.length≤30*24 := by
    rw [six_permutations_length _ (by rfl)]
  rw [insertionFilter_blocks nineCode 6 4 0 _ 30 24 hl]
  simp only [nineInsertionFast_correct]
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).flatMap (fun j =>
    nineInsertionFast 6 4 0 ((([1,2,3,5,7,8] : List (Fin 9)).permutations'.drop (30*j)).take 30)) = _
  norm_num only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [nineSliceSearch6_4_0, nineSliceSearch6_4_1, nineSliceSearch6_4_2, nineSliceSearch6_4_3, nineSliceSearch6_4_4, nineSliceSearch6_4_5, nineSliceSearch6_4_6, nineSliceSearch6_4_7, nineSliceSearch6_4_8, nineSliceSearch6_4_9, nineSliceSearch6_4_10, nineSliceSearch6_4_11, nineSliceSearch6_4_12, nineSliceSearch6_4_13, nineSliceSearch6_4_14, nineSliceSearch6_4_15, nineSliceSearch6_4_16, nineSliceSearch6_4_17, nineSliceSearch6_4_18, nineSliceSearch6_4_19, nineSliceSearch6_4_20, nineSliceSearch6_4_21, nineSliceSearch6_4_22, nineSliceSearch6_4_23,List.append_nil]
  simp only [nineTables6_4,List.append_assoc]

end ExactPath.TipGap.Finite
