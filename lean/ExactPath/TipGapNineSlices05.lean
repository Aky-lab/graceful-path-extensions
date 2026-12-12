import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice0_5_0 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_0 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice0_5_0 := by decide +kernel

def nineSlice0_5_1 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_1 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice0_5_1 := by decide +kernel

def nineSlice0_5_2 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_2 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice0_5_2 := by decide +kernel

def nineSlice0_5_3 : List (List (Fin 9)) := [[0,5,6,7,8,3,1,2,4],[0,5,6,7,8,1,3,4,2]]
theorem nineSliceSearch0_5_3 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice0_5_3 := by decide +kernel

def nineSlice0_5_4 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_4 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice0_5_4 := by decide +kernel

def nineSlice0_5_5 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_5 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice0_5_5 := by decide +kernel

def nineSlice0_5_6 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_6 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice0_5_6 := by decide +kernel

def nineSlice0_5_7 : List (List (Fin 9)) := [[0,5,7,6,8,3,1,2,4],[0,5,7,6,8,1,3,4,2]]
theorem nineSliceSearch0_5_7 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice0_5_7 := by decide +kernel

def nineSlice0_5_8 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_8 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice0_5_8 := by decide +kernel

def nineSlice0_5_9 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_9 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice0_5_9 := by decide +kernel

def nineSlice0_5_10 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_10 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice0_5_10 := by decide +kernel

def nineSlice0_5_11 : List (List (Fin 9)) := [[0,5,7,8,6,3,1,2,4],[0,5,7,8,6,1,3,4,2]]
theorem nineSliceSearch0_5_11 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice0_5_11 := by decide +kernel

def nineSlice0_5_12 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_12 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice0_5_12 := by decide +kernel

def nineSlice0_5_13 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_13 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice0_5_13 := by decide +kernel

def nineSlice0_5_14 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_14 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice0_5_14 := by decide +kernel

def nineSlice0_5_15 : List (List (Fin 9)) := [[0,5,6,8,7,3,1,2,4],[0,5,6,8,7,1,3,4,2]]
theorem nineSliceSearch0_5_15 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice0_5_15 := by decide +kernel

def nineSlice0_5_16 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_16 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice0_5_16 := by decide +kernel

def nineSlice0_5_17 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_17 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice0_5_17 := by decide +kernel

def nineSlice0_5_18 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_18 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice0_5_18 := by decide +kernel

def nineSlice0_5_19 : List (List (Fin 9)) := [[0,5,8,6,7,3,1,2,4],[0,5,8,6,7,1,3,4,2]]
theorem nineSliceSearch0_5_19 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice0_5_19 := by decide +kernel

def nineSlice0_5_20 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_20 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice0_5_20 := by decide +kernel

def nineSlice0_5_21 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_21 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice0_5_21 := by decide +kernel

def nineSlice0_5_22 : List (List (Fin 9)) := []
theorem nineSliceSearch0_5_22 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice0_5_22 := by decide +kernel

def nineSlice0_5_23 : List (List (Fin 9)) := [[0,5,8,7,6,3,1,2,4],[0,5,8,7,6,1,3,4,2]]
theorem nineSliceSearch0_5_23 : nineInsertionFast 0 5 1
    ((([2,3,4,6,7,8] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice0_5_23 := by decide +kernel

end ExactPath.TipGap.Finite
