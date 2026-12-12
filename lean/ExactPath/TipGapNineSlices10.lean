import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice1_0_0 : List (List (Fin 9)) := [[1,0,3,5,6,7,8,4,2],[1,0,5,3,6,7,8,4,2],[1,0,5,6,3,7,8,4,2]]
theorem nineSliceSearch1_0_0 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice1_0_0 := by decide +kernel

def nineSlice1_0_1 : List (List (Fin 9)) := [[1,0,3,6,5,7,8,4,2],[1,0,6,3,5,7,8,4,2],[1,0,6,5,3,7,8,4,2]]
theorem nineSliceSearch1_0_1 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice1_0_1 := by decide +kernel

def nineSlice1_0_2 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_2 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice1_0_2 := by decide +kernel

def nineSlice1_0_3 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_3 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice1_0_3 := by decide +kernel

def nineSlice1_0_4 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_4 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice1_0_4 := by decide +kernel

def nineSlice1_0_5 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_5 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice1_0_5 := by decide +kernel

def nineSlice1_0_6 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_6 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice1_0_6 := by decide +kernel

def nineSlice1_0_7 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_7 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice1_0_7 := by decide +kernel

def nineSlice1_0_8 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_8 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice1_0_8 := by decide +kernel

def nineSlice1_0_9 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_9 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice1_0_9 := by decide +kernel

def nineSlice1_0_10 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_10 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice1_0_10 := by decide +kernel

def nineSlice1_0_11 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_11 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice1_0_11 := by decide +kernel

def nineSlice1_0_12 : List (List (Fin 9)) := [[1,0,3,5,6,8,7,2,4],[1,0,5,3,6,8,7,2,4],[1,0,5,6,3,8,7,2,4]]
theorem nineSliceSearch1_0_12 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice1_0_12 := by decide +kernel

def nineSlice1_0_13 : List (List (Fin 9)) := [[1,0,3,6,5,8,7,2,4],[1,0,6,3,5,8,7,2,4],[1,0,6,5,3,8,7,2,4]]
theorem nineSliceSearch1_0_13 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice1_0_13 := by decide +kernel

def nineSlice1_0_14 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_14 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice1_0_14 := by decide +kernel

def nineSlice1_0_15 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_15 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice1_0_15 := by decide +kernel

def nineSlice1_0_16 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_16 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice1_0_16 := by decide +kernel

def nineSlice1_0_17 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_17 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice1_0_17 := by decide +kernel

def nineSlice1_0_18 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_18 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice1_0_18 := by decide +kernel

def nineSlice1_0_19 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_19 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice1_0_19 := by decide +kernel

def nineSlice1_0_20 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_20 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice1_0_20 := by decide +kernel

def nineSlice1_0_21 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_21 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice1_0_21 := by decide +kernel

def nineSlice1_0_22 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_22 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice1_0_22 := by decide +kernel

def nineSlice1_0_23 : List (List (Fin 9)) := []
theorem nineSliceSearch1_0_23 : nineInsertionFast 1 0 2
    ((([3,4,5,6,7,8] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice1_0_23 := by decide +kernel

end ExactPath.TipGap.Finite
