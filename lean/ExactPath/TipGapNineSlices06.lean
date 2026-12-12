import ExactPath.TipGapNineFastCheck
import ExactPath.TipGapFiniteOrderBlocks

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def nineSlice0_6_0 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_0 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 0).take 30)=nineSlice0_6_0 := by decide +kernel

def nineSlice0_6_1 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_1 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 30).take 30)=nineSlice0_6_1 := by decide +kernel

def nineSlice0_6_2 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_2 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 60).take 30)=nineSlice0_6_2 := by decide +kernel

def nineSlice0_6_3 : List (List (Fin 9)) := [[0,6,5,7,8,2,4,3,1],[0,6,5,7,8,4,2,1,3]]
theorem nineSliceSearch0_6_3 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 90).take 30)=nineSlice0_6_3 := by decide +kernel

def nineSlice0_6_4 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_4 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 120).take 30)=nineSlice0_6_4 := by decide +kernel

def nineSlice0_6_5 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_5 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 150).take 30)=nineSlice0_6_5 := by decide +kernel

def nineSlice0_6_6 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_6 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 180).take 30)=nineSlice0_6_6 := by decide +kernel

def nineSlice0_6_7 : List (List (Fin 9)) := [[0,6,7,5,8,2,4,3,1],[0,6,7,5,8,4,2,1,3]]
theorem nineSliceSearch0_6_7 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 210).take 30)=nineSlice0_6_7 := by decide +kernel

def nineSlice0_6_8 : List (List (Fin 9)) := [[0,6,4,7,8,1,3,2,5],[0,6,4,7,8,3,1,5,2],[0,6,4,7,8,5,1,2,3],[0,6,4,7,8,1,5,3,2]]
theorem nineSliceSearch0_6_8 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 240).take 30)=nineSlice0_6_8 := by decide +kernel

def nineSlice0_6_9 : List (List (Fin 9)) := [[0,6,7,4,8,1,3,2,5],[0,6,7,4,8,3,1,5,2],[0,6,7,4,8,5,1,2,3],[0,6,7,4,8,1,5,3,2]]
theorem nineSliceSearch0_6_9 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 270).take 30)=nineSlice0_6_9 := by decide +kernel

def nineSlice0_6_10 : List (List (Fin 9)) := [[0,6,2,7,8,3,1,4,5],[0,6,7,2,8,3,1,4,5],[0,6,7,8,2,3,1,4,5],[0,6,7,8,4,1,3,2,5],[0,6,7,8,4,3,1,5,2],[0,6,7,8,4,5,1,2,3],[0,6,7,8,4,1,5,3,2]]
theorem nineSliceSearch0_6_10 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 300).take 30)=nineSlice0_6_10 := by decide +kernel

def nineSlice0_6_11 : List (List (Fin 9)) := [[0,6,2,7,8,1,3,5,4],[0,6,7,2,8,1,3,5,4],[0,6,7,8,2,1,3,5,4],[0,6,7,8,5,2,4,3,1],[0,6,7,8,5,4,2,1,3]]
theorem nineSliceSearch0_6_11 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 330).take 30)=nineSlice0_6_11 := by decide +kernel

def nineSlice0_6_12 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_12 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 360).take 30)=nineSlice0_6_12 := by decide +kernel

def nineSlice0_6_13 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_13 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 390).take 30)=nineSlice0_6_13 := by decide +kernel

def nineSlice0_6_14 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_14 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 420).take 30)=nineSlice0_6_14 := by decide +kernel

def nineSlice0_6_15 : List (List (Fin 9)) := [[0,6,5,8,7,2,4,3,1],[0,6,5,8,7,4,2,1,3]]
theorem nineSliceSearch0_6_15 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 450).take 30)=nineSlice0_6_15 := by decide +kernel

def nineSlice0_6_16 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_16 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 480).take 30)=nineSlice0_6_16 := by decide +kernel

def nineSlice0_6_17 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_17 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 510).take 30)=nineSlice0_6_17 := by decide +kernel

def nineSlice0_6_18 : List (List (Fin 9)) := []
theorem nineSliceSearch0_6_18 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 540).take 30)=nineSlice0_6_18 := by decide +kernel

def nineSlice0_6_19 : List (List (Fin 9)) := [[0,6,8,5,7,2,4,3,1],[0,6,8,5,7,4,2,1,3]]
theorem nineSliceSearch0_6_19 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 570).take 30)=nineSlice0_6_19 := by decide +kernel

def nineSlice0_6_20 : List (List (Fin 9)) := [[0,6,4,8,7,1,3,2,5],[0,6,4,8,7,3,1,5,2],[0,6,4,8,7,5,1,2,3],[0,6,4,8,7,1,5,3,2]]
theorem nineSliceSearch0_6_20 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 600).take 30)=nineSlice0_6_20 := by decide +kernel

def nineSlice0_6_21 : List (List (Fin 9)) := [[0,6,8,4,7,1,3,2,5],[0,6,8,4,7,3,1,5,2],[0,6,8,4,7,5,1,2,3],[0,6,8,4,7,1,5,3,2]]
theorem nineSliceSearch0_6_21 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 630).take 30)=nineSlice0_6_21 := by decide +kernel

def nineSlice0_6_22 : List (List (Fin 9)) := [[0,6,2,8,7,3,1,4,5],[0,6,8,2,7,3,1,4,5],[0,6,8,7,2,3,1,4,5],[0,6,8,7,4,1,3,2,5],[0,6,8,7,4,3,1,5,2],[0,6,8,7,4,5,1,2,3],[0,6,8,7,4,1,5,3,2]]
theorem nineSliceSearch0_6_22 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 660).take 30)=nineSlice0_6_22 := by decide +kernel

def nineSlice0_6_23 : List (List (Fin 9)) := [[0,6,2,8,7,1,3,5,4],[0,6,8,2,7,1,3,5,4],[0,6,8,7,2,1,3,5,4],[0,6,8,7,5,2,4,3,1],[0,6,8,7,5,4,2,1,3]]
theorem nineSliceSearch0_6_23 : nineInsertionFast 0 6 1
    ((([2,3,4,5,7,8] : List (Fin 9)).permutations'.drop 690).take 30)=nineSlice0_6_23 := by decide +kernel

end ExactPath.TipGap.Finite
