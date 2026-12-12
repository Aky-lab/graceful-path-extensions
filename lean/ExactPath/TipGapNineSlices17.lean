import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice1_7_0 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_0 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice1_7_0 := by decide +kernel

def nineSlice1_7_1 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_1 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice1_7_1 := by decide +kernel

def nineSlice1_7_2 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_2 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice1_7_2 := by decide +kernel

def nineSlice1_7_3 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_3 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice1_7_3 := by decide +kernel

def nineSlice1_7_4 : List (List (Fin 9)) := [[1,7,2,4,6,3,0,5,8],[1,7,4,2,6,3,0,5,8],[1,7,4,6,2,3,0,5,8]]
theorem nineSliceSearch1_7_4 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice1_7_4 := by decide +kernel

def nineSlice1_7_5 : List (List (Fin 9)) := [[1,7,2,6,4,3,0,5,8],[1,7,6,2,4,3,0,5,8],[1,7,6,4,2,3,0,5,8]]
theorem nineSliceSearch1_7_5 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice1_7_5 := by decide +kernel

def nineSlice1_7_6 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_6 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice1_7_6 := by decide +kernel

def nineSlice1_7_7 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_7 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice1_7_7 := by decide +kernel

def nineSlice1_7_8 : List (List (Fin 9)) := [[1,7,2,4,6,0,3,8,5],[1,7,4,2,6,0,3,8,5],[1,7,4,6,2,0,3,8,5]]
theorem nineSliceSearch1_7_8 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice1_7_8 := by decide +kernel

def nineSlice1_7_9 : List (List (Fin 9)) := [[1,7,2,6,4,0,3,8,5],[1,7,6,2,4,0,3,8,5],[1,7,6,4,2,0,3,8,5]]
theorem nineSliceSearch1_7_9 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice1_7_9 := by decide +kernel

def nineSlice1_7_10 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_10 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice1_7_10 := by decide +kernel

def nineSlice1_7_11 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_11 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice1_7_11 := by decide +kernel

def nineSlice1_7_12 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_12 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice1_7_12 := by decide +kernel

def nineSlice1_7_13 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_13 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice1_7_13 := by decide +kernel

def nineSlice1_7_14 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_14 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice1_7_14 := by decide +kernel

def nineSlice1_7_15 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_15 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice1_7_15 := by decide +kernel

def nineSlice1_7_16 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_16 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice1_7_16 := by decide +kernel

def nineSlice1_7_17 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_17 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice1_7_17 := by decide +kernel

def nineSlice1_7_18 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_18 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice1_7_18 := by decide +kernel

def nineSlice1_7_19 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_19 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice1_7_19 := by decide +kernel

def nineSlice1_7_20 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_20 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice1_7_20 := by decide +kernel

def nineSlice1_7_21 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_21 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice1_7_21 := by decide +kernel

def nineSlice1_7_22 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_22 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice1_7_22 := by decide +kernel

def nineSlice1_7_23 : List (List (Fin 9)) := []
theorem nineSliceSearch1_7_23 : nineInsertionFast 1 7 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice1_7_23 := by decide +kernel

end ExactPath.TipGap.Finite
