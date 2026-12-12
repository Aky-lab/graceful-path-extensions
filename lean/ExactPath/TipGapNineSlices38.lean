import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice3_8_0 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_0 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice3_8_0 := by decide +kernel

def nineSlice3_8_1 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_1 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice3_8_1 := by decide +kernel

def nineSlice3_8_2 : List (List (Fin 9)) := [[3,8,2,5,6,0,1,4,7],[3,8,5,2,6,0,1,4,7],[3,8,5,6,2,0,1,4,7]]
theorem nineSliceSearch3_8_2 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice3_8_2 := by decide +kernel

def nineSlice3_8_3 : List (List (Fin 9)) := [[3,8,2,5,6,1,0,7,4],[3,8,5,2,6,1,0,7,4],[3,8,5,6,2,1,0,7,4]]
theorem nineSliceSearch3_8_3 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice3_8_3 := by decide +kernel

def nineSlice3_8_4 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_4 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice3_8_4 := by decide +kernel

def nineSlice3_8_5 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_5 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice3_8_5 := by decide +kernel

def nineSlice3_8_6 : List (List (Fin 9)) := [[3,8,2,6,5,0,1,4,7],[3,8,6,2,5,0,1,4,7],[3,8,6,5,2,0,1,4,7]]
theorem nineSliceSearch3_8_6 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice3_8_6 := by decide +kernel

def nineSlice3_8_7 : List (List (Fin 9)) := [[3,8,2,6,5,1,0,7,4],[3,8,6,2,5,1,0,7,4],[3,8,6,5,2,1,0,7,4]]
theorem nineSliceSearch3_8_7 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice3_8_7 := by decide +kernel

def nineSlice3_8_8 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_8 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice3_8_8 := by decide +kernel

def nineSlice3_8_9 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_9 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice3_8_9 := by decide +kernel

def nineSlice3_8_10 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_10 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice3_8_10 := by decide +kernel

def nineSlice3_8_11 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_11 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice3_8_11 := by decide +kernel

def nineSlice3_8_12 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_12 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice3_8_12 := by decide +kernel

def nineSlice3_8_13 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_13 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice3_8_13 := by decide +kernel

def nineSlice3_8_14 : List (List (Fin 9)) := [[3,8,2,5,7,1,0,4,6],[3,8,5,2,7,1,0,4,6],[3,8,5,7,2,1,0,4,6]]
theorem nineSliceSearch3_8_14 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice3_8_14 := by decide +kernel

def nineSlice3_8_15 : List (List (Fin 9)) := [[3,8,2,5,7,0,1,6,4],[3,8,5,2,7,0,1,6,4],[3,8,5,7,2,0,1,6,4]]
theorem nineSliceSearch3_8_15 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice3_8_15 := by decide +kernel

def nineSlice3_8_16 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_16 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice3_8_16 := by decide +kernel

def nineSlice3_8_17 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_17 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice3_8_17 := by decide +kernel

def nineSlice3_8_18 : List (List (Fin 9)) := [[3,8,2,7,5,1,0,4,6],[3,8,7,2,5,1,0,4,6],[3,8,7,5,2,1,0,4,6]]
theorem nineSliceSearch3_8_18 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice3_8_18 := by decide +kernel

def nineSlice3_8_19 : List (List (Fin 9)) := [[3,8,2,7,5,0,1,6,4],[3,8,7,2,5,0,1,6,4],[3,8,7,5,2,0,1,6,4]]
theorem nineSliceSearch3_8_19 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice3_8_19 := by decide +kernel

def nineSlice3_8_20 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_20 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice3_8_20 := by decide +kernel

def nineSlice3_8_21 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_21 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice3_8_21 := by decide +kernel

def nineSlice3_8_22 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_22 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice3_8_22 := by decide +kernel

def nineSlice3_8_23 : List (List (Fin 9)) := []
theorem nineSliceSearch3_8_23 : nineInsertionFast 3 8 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice3_8_23 := by decide +kernel

end ExactPath.TipGap.Finite
