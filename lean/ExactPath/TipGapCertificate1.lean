import ExactPath.TipGapEnumeration

namespace ExactPath.TipGap
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def representatives1_0 : List Core :=
  []

theorem searchAt1_0 : coreSearchAtAB 1 0 = representatives1_0 := by decide +kernel

def representatives1_1 : List Core :=
  []

theorem searchAt1_1 : coreSearchAtAB 1 1 = representatives1_1 := by decide +kernel

def representatives1_2 : List Core :=
  []

theorem searchAt1_2 : coreSearchAtAB 1 2 = representatives1_2 := by decide +kernel

def representatives1_3 : List Core :=
  []

theorem searchAt1_3 : coreSearchAtAB 1 3 = representatives1_3 := by decide +kernel

def representatives1_4 : List Core :=
  []

theorem searchAt1_4 : coreSearchAtAB 1 4 = representatives1_4 := by decide +kernel

def representatives1_5 : List Core :=
  []

theorem searchAt1_5 : coreSearchAtAB 1 5 = representatives1_5 := by decide +kernel

def representatives1_6 : List Core :=
  []

theorem searchAt1_6 : coreSearchAtAB 1 6 = representatives1_6 := by decide +kernel

def representatives1_7 : List Core :=
  []

theorem searchAt1_7 : coreSearchAtAB 1 7 = representatives1_7 := by decide +kernel

def representatives1_8 : List Core :=
  []

theorem searchAt1_8 : coreSearchAtAB 1 8 = representatives1_8 := by decide +kernel

def representatives1_9 : List Core :=
  [![1,9,0,4,3,6],
   ![1,9,0,4,6,7],
   ![1,9,0,8,7,2],
   ![1,9,4,0,6,3],
   ![1,9,4,0,7,6],
   ![1,9,8,0,2,7]]

theorem searchAt1_9 : coreSearchAtAB 1 9 = representatives1_9 := by decide +kernel

def representatives1 : List Core := representatives1_0 ++ representatives1_1 ++ representatives1_2 ++ representatives1_3 ++ representatives1_4 ++ representatives1_5 ++ representatives1_6 ++ representatives1_7 ++ representatives1_8 ++ representatives1_9

theorem searchAt1 : coreSearchAt 1 = representatives1 := by
  simp [coreSearchAt, List.finRange_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    searchAt1_0, searchAt1_1, searchAt1_2, searchAt1_3, searchAt1_4, searchAt1_5, searchAt1_6, searchAt1_7, searchAt1_8, searchAt1_9, representatives1]

end ExactPath.TipGap
