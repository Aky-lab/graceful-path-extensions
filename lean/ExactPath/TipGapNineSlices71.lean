import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice7_1_0 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_0 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice7_1_0 := by decide +kernel

def nineSlice7_1_1 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_1 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice7_1_1 := by decide +kernel

def nineSlice7_1_2 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_2 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice7_1_2 := by decide +kernel

def nineSlice7_1_3 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_3 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice7_1_3 := by decide +kernel

def nineSlice7_1_4 : List (List (Fin 9)) := [[7,1,2,4,6,5,8,3,0],[7,1,4,2,6,5,8,3,0],[7,1,4,6,2,5,8,3,0]]
theorem nineSliceSearch7_1_4 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice7_1_4 := by decide +kernel

def nineSlice7_1_5 : List (List (Fin 9)) := [[7,1,2,6,4,5,8,3,0],[7,1,6,2,4,5,8,3,0],[7,1,6,4,2,5,8,3,0]]
theorem nineSliceSearch7_1_5 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice7_1_5 := by decide +kernel

def nineSlice7_1_6 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_6 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice7_1_6 := by decide +kernel

def nineSlice7_1_7 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_7 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice7_1_7 := by decide +kernel

def nineSlice7_1_8 : List (List (Fin 9)) := [[7,1,2,4,6,8,5,0,3],[7,1,4,2,6,8,5,0,3],[7,1,4,6,2,8,5,0,3]]
theorem nineSliceSearch7_1_8 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice7_1_8 := by decide +kernel

def nineSlice7_1_9 : List (List (Fin 9)) := [[7,1,2,6,4,8,5,0,3],[7,1,6,2,4,8,5,0,3],[7,1,6,4,2,8,5,0,3]]
theorem nineSliceSearch7_1_9 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice7_1_9 := by decide +kernel

def nineSlice7_1_10 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_10 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice7_1_10 := by decide +kernel

def nineSlice7_1_11 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_11 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice7_1_11 := by decide +kernel

def nineSlice7_1_12 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_12 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice7_1_12 := by decide +kernel

def nineSlice7_1_13 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_13 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice7_1_13 := by decide +kernel

def nineSlice7_1_14 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_14 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice7_1_14 := by decide +kernel

def nineSlice7_1_15 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_15 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice7_1_15 := by decide +kernel

def nineSlice7_1_16 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_16 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice7_1_16 := by decide +kernel

def nineSlice7_1_17 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_17 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice7_1_17 := by decide +kernel

def nineSlice7_1_18 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_18 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice7_1_18 := by decide +kernel

def nineSlice7_1_19 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_19 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice7_1_19 := by decide +kernel

def nineSlice7_1_20 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_20 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice7_1_20 := by decide +kernel

def nineSlice7_1_21 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_21 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice7_1_21 := by decide +kernel

def nineSlice7_1_22 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_22 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice7_1_22 := by decide +kernel

def nineSlice7_1_23 : List (List (Fin 9)) := []
theorem nineSliceSearch7_1_23 : nineInsertionFast 7 1 0
    ((([2,3,4,5,6,8] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice7_1_23 := by decide +kernel

end ExactPath.TipGap.Finite
