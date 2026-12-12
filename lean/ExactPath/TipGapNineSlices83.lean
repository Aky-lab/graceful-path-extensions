import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice8_3_0 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_0 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice8_3_0 := by decide +kernel

def nineSlice8_3_1 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_1 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice8_3_1 := by decide +kernel

def nineSlice8_3_2 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_2 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice8_3_2 := by decide +kernel

def nineSlice8_3_3 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_3 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice8_3_3 := by decide +kernel

def nineSlice8_3_4 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_4 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice8_3_4 := by decide +kernel

def nineSlice8_3_5 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_5 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice8_3_5 := by decide +kernel

def nineSlice8_3_6 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_6 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice8_3_6 := by decide +kernel

def nineSlice8_3_7 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_7 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice8_3_7 := by decide +kernel

def nineSlice8_3_8 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_8 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice8_3_8 := by decide +kernel

def nineSlice8_3_9 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_9 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice8_3_9 := by decide +kernel

def nineSlice8_3_10 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_10 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice8_3_10 := by decide +kernel

def nineSlice8_3_11 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_11 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice8_3_11 := by decide +kernel

def nineSlice8_3_12 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_12 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice8_3_12 := by decide +kernel

def nineSlice8_3_13 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_13 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice8_3_13 := by decide +kernel

def nineSlice8_3_14 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_14 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice8_3_14 := by decide +kernel

def nineSlice8_3_15 : List (List (Fin 9)) := [[8,3,0,1,2,5,7,6,4],[8,3,1,0,2,5,7,6,4],[8,3,1,2,0,5,7,6,4],[8,3,0,2,1,5,7,6,4],[8,3,2,0,1,5,7,6,4],[8,3,2,1,0,5,7,6,4]]
theorem nineSliceSearch8_3_15 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice8_3_15 := by decide +kernel

def nineSlice8_3_16 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_16 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice8_3_16 := by decide +kernel

def nineSlice8_3_17 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_17 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice8_3_17 := by decide +kernel

def nineSlice8_3_18 : List (List (Fin 9)) := [[8,3,0,1,2,7,5,4,6],[8,3,1,0,2,7,5,4,6],[8,3,1,2,0,7,5,4,6],[8,3,0,2,1,7,5,4,6],[8,3,2,0,1,7,5,4,6],[8,3,2,1,0,7,5,4,6]]
theorem nineSliceSearch8_3_18 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice8_3_18 := by decide +kernel

def nineSlice8_3_19 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_19 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice8_3_19 := by decide +kernel

def nineSlice8_3_20 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_20 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice8_3_20 := by decide +kernel

def nineSlice8_3_21 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_21 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice8_3_21 := by decide +kernel

def nineSlice8_3_22 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_22 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice8_3_22 := by decide +kernel

def nineSlice8_3_23 : List (List (Fin 9)) := []
theorem nineSliceSearch8_3_23 : nineInsertionFast 8 3 0
    ((([1,2,4,5,6,7] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice8_3_23 := by decide +kernel

end ExactPath.TipGap.Finite
