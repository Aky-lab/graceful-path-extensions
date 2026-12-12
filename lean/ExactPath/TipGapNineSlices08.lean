import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice0_8_0 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_0 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice0_8_0 := by decide +kernel

def nineSlice0_8_1 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_1 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice0_8_1 := by decide +kernel

def nineSlice0_8_2 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_2 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice0_8_2 := by decide +kernel

def nineSlice0_8_3 : List (List (Fin 9)) := [[0,8,2,5,6,7,1,3,4],[0,8,5,2,6,7,1,3,4],[0,8,5,6,2,7,1,3,4],[0,8,2,5,6,1,7,4,3],[0,8,5,2,6,1,7,4,3],[0,8,5,6,2,1,7,4,3]]
theorem nineSliceSearch0_8_3 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice0_8_3 := by decide +kernel

def nineSlice0_8_4 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_4 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice0_8_4 := by decide +kernel

def nineSlice0_8_5 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_5 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice0_8_5 := by decide +kernel

def nineSlice0_8_6 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_6 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice0_8_6 := by decide +kernel

def nineSlice0_8_7 : List (List (Fin 9)) := [[0,8,2,6,5,7,1,3,4],[0,8,6,2,5,7,1,3,4],[0,8,6,5,2,7,1,3,4],[0,8,2,6,5,1,7,4,3],[0,8,6,2,5,1,7,4,3],[0,8,6,5,2,1,7,4,3]]
theorem nineSliceSearch0_8_7 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice0_8_7 := by decide +kernel

def nineSlice0_8_8 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_8 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice0_8_8 := by decide +kernel

def nineSlice0_8_9 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_9 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice0_8_9 := by decide +kernel

def nineSlice0_8_10 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_10 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice0_8_10 := by decide +kernel

def nineSlice0_8_11 : List (List (Fin 9)) := [[0,8,2,6,7,3,5,4,1],[0,8,6,2,7,3,5,4,1],[0,8,6,7,2,3,5,4,1],[0,8,2,6,7,5,3,1,4],[0,8,6,2,7,5,3,1,4],[0,8,6,7,2,5,3,1,4]]
theorem nineSliceSearch0_8_11 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice0_8_11 := by decide +kernel

def nineSlice0_8_12 : List (List (Fin 9)) := [[0,8,4,5,7,2,6,1,3],[0,8,4,5,7,6,2,3,1]]
theorem nineSliceSearch0_8_12 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice0_8_12 := by decide +kernel

def nineSlice0_8_13 : List (List (Fin 9)) := [[0,8,5,4,7,2,6,1,3],[0,8,5,4,7,6,2,3,1]]
theorem nineSliceSearch0_8_13 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice0_8_13 := by decide +kernel

def nineSlice0_8_14 : List (List (Fin 9)) := [[0,8,3,5,7,2,4,1,6],[0,8,3,5,7,4,2,6,1],[0,8,5,3,7,2,4,1,6],[0,8,5,3,7,4,2,6,1],[0,8,5,7,3,2,4,1,6],[0,8,5,7,3,4,2,6,1],[0,8,5,7,4,2,6,1,3],[0,8,5,7,4,6,2,3,1]]
theorem nineSliceSearch0_8_14 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice0_8_14 := by decide +kernel

def nineSlice0_8_15 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_15 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice0_8_15 := by decide +kernel

def nineSlice0_8_16 : List (List (Fin 9)) := [[0,8,4,7,5,2,6,1,3],[0,8,4,7,5,6,2,3,1]]
theorem nineSliceSearch0_8_16 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice0_8_16 := by decide +kernel

def nineSlice0_8_17 : List (List (Fin 9)) := [[0,8,7,4,5,2,6,1,3],[0,8,7,4,5,6,2,3,1]]
theorem nineSliceSearch0_8_17 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice0_8_17 := by decide +kernel

def nineSlice0_8_18 : List (List (Fin 9)) := [[0,8,3,7,5,2,4,1,6],[0,8,3,7,5,4,2,6,1],[0,8,7,3,5,2,4,1,6],[0,8,7,3,5,4,2,6,1],[0,8,7,5,3,2,4,1,6],[0,8,7,5,3,4,2,6,1],[0,8,7,5,4,2,6,1,3],[0,8,7,5,4,6,2,3,1]]
theorem nineSliceSearch0_8_18 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice0_8_18 := by decide +kernel

def nineSlice0_8_19 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_19 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice0_8_19 := by decide +kernel

def nineSlice0_8_20 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_20 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice0_8_20 := by decide +kernel

def nineSlice0_8_21 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_21 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice0_8_21 := by decide +kernel

def nineSlice0_8_22 : List (List (Fin 9)) := []
theorem nineSliceSearch0_8_22 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice0_8_22 := by decide +kernel

def nineSlice0_8_23 : List (List (Fin 9)) := [[0,8,2,7,6,3,5,4,1],[0,8,7,2,6,3,5,4,1],[0,8,7,6,2,3,5,4,1],[0,8,2,7,6,5,3,1,4],[0,8,7,2,6,5,3,1,4],[0,8,7,6,2,5,3,1,4]]
theorem nineSliceSearch0_8_23 : nineInsertionFast 0 8 1
    ((([2,3,4,5,6,7] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice0_8_23 := by decide +kernel

end ExactPath.TipGap.Finite
