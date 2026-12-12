import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice8_2_0 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_0 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice8_2_0 := by decide +kernel

def nineSlice8_2_1 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_1 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice8_2_1 := by decide +kernel

def nineSlice8_2_2 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_2 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice8_2_2 := by decide +kernel

def nineSlice8_2_3 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_3 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice8_2_3 := by decide +kernel

def nineSlice8_2_4 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_4 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice8_2_4 := by decide +kernel

def nineSlice8_2_5 : List (List (Fin 9)) := [[8,2,0,1,3,6,4,5,7],[8,2,1,0,3,6,4,5,7],[8,2,1,3,0,6,4,5,7],[8,2,0,3,1,6,4,5,7],[8,2,3,0,1,6,4,5,7],[8,2,3,1,0,6,4,5,7]]
theorem nineSliceSearch8_2_5 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice8_2_5 := by decide +kernel

def nineSlice8_2_6 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_6 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice8_2_6 := by decide +kernel

def nineSlice8_2_7 : List (List (Fin 9)) := [[8,2,0,1,6,5,7,4,3],[8,2,1,0,6,5,7,4,3],[8,2,1,6,0,5,7,4,3],[8,2,0,6,1,5,7,4,3],[8,2,6,0,1,5,7,4,3],[8,2,6,1,0,5,7,4,3]]
theorem nineSliceSearch8_2_7 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice8_2_7 := by decide +kernel

def nineSlice8_2_8 : List (List (Fin 9)) := [[8,2,0,1,3,4,6,7,5],[8,2,1,0,3,4,6,7,5],[8,2,1,3,0,4,6,7,5],[8,2,0,3,1,4,6,7,5],[8,2,3,0,1,4,6,7,5],[8,2,3,1,0,4,6,7,5]]
theorem nineSliceSearch8_2_8 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice8_2_8 := by decide +kernel

def nineSlice8_2_9 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_9 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice8_2_9 := by decide +kernel

def nineSlice8_2_10 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_10 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice8_2_10 := by decide +kernel

def nineSlice8_2_11 : List (List (Fin 9)) := [[8,2,0,1,6,7,5,3,4],[8,2,1,0,6,7,5,3,4],[8,2,1,6,0,7,5,3,4],[8,2,0,6,1,7,5,3,4],[8,2,6,0,1,7,5,3,4],[8,2,6,1,0,7,5,3,4]]
theorem nineSliceSearch8_2_11 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice8_2_11 := by decide +kernel

def nineSlice8_2_12 : List (List (Fin 9)) := [[8,2,0,1,4,5,7,3,6],[8,2,1,0,4,5,7,3,6],[8,2,1,4,0,5,7,3,6],[8,2,0,4,1,5,7,3,6],[8,2,4,0,1,5,7,3,6],[8,2,4,1,0,5,7,3,6]]
theorem nineSliceSearch8_2_12 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice8_2_12 := by decide +kernel

def nineSlice8_2_13 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_13 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice8_2_13 := by decide +kernel

def nineSlice8_2_14 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_14 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice8_2_14 := by decide +kernel

def nineSlice8_2_15 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_15 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice8_2_15 := by decide +kernel

def nineSlice8_2_16 : List (List (Fin 9)) := [[8,2,0,1,4,7,3,5,6],[8,2,1,0,4,7,3,5,6],[8,2,1,4,0,7,3,5,6],[8,2,0,4,1,7,3,5,6],[8,2,4,0,1,7,3,5,6],[8,2,4,1,0,7,3,5,6],[8,2,0,1,4,7,5,6,3],[8,2,1,0,4,7,5,6,3],[8,2,1,4,0,7,5,6,3],[8,2,0,4,1,7,5,6,3],[8,2,4,0,1,7,5,6,3],[8,2,4,1,0,7,5,6,3]]
theorem nineSliceSearch8_2_16 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice8_2_16 := by decide +kernel

def nineSlice8_2_17 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_17 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice8_2_17 := by decide +kernel

def nineSlice8_2_18 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_18 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice8_2_18 := by decide +kernel

def nineSlice8_2_19 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_19 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice8_2_19 := by decide +kernel

def nineSlice8_2_20 : List (List (Fin 9)) := [[8,2,0,1,4,3,7,6,5],[8,2,1,0,4,3,7,6,5],[8,2,1,4,0,3,7,6,5],[8,2,0,4,1,3,7,6,5],[8,2,4,0,1,3,7,6,5],[8,2,4,1,0,3,7,6,5]]
theorem nineSliceSearch8_2_20 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice8_2_20 := by decide +kernel

def nineSlice8_2_21 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_21 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice8_2_21 := by decide +kernel

def nineSlice8_2_22 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_22 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice8_2_22 := by decide +kernel

def nineSlice8_2_23 : List (List (Fin 9)) := []
theorem nineSliceSearch8_2_23 : nineInsertionFast 8 2 0
    ((([1,3,4,5,6,7] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice8_2_23 := by decide +kernel

end ExactPath.TipGap.Finite
