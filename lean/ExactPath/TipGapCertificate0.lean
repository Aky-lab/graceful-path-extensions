import ExactPath.TipGapEnumeration

namespace ExactPath.TipGap
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def representatives0_0 : List Core :=
  []

theorem searchAt0_0 : coreSearchAtAB 0 0 = representatives0_0 := by decide +kernel

def representatives0_1 : List Core :=
  []

theorem searchAt0_1 : coreSearchAtAB 0 1 = representatives0_1 := by decide +kernel

def representatives0_2 : List Core :=
  []

theorem searchAt0_2 : coreSearchAtAB 0 2 = representatives0_2 := by decide +kernel

def representatives0_3 : List Core :=
  []

theorem searchAt0_3 : coreSearchAtAB 0 3 = representatives0_3 := by decide +kernel

def representatives0_4 : List Core :=
  []

theorem searchAt0_4 : coreSearchAtAB 0 4 = representatives0_4 := by decide +kernel

def representatives0_5 : List Core :=
  [![0,5,1,3,4,2],
   ![0,5,3,1,2,4]]

theorem searchAt0_5 : coreSearchAtAB 0 5 = representatives0_5 := by decide +kernel

def representatives0_6 : List Core :=
  [![0,6,1,3,2,5],
   ![0,6,1,3,5,4],
   ![0,6,1,5,3,2],
   ![0,6,2,4,3,1],
   ![0,6,3,1,4,5],
   ![0,6,3,1,5,2],
   ![0,6,4,2,1,3],
   ![0,6,5,1,2,3]]

theorem searchAt0_6 : coreSearchAtAB 0 6 = representatives0_6 := by decide +kernel

def representatives0_7 : List Core :=
  []

theorem searchAt0_7 : coreSearchAtAB 0 7 = representatives0_7 := by decide +kernel

def representatives0_8 : List Core :=
  [![0,8,1,7,4,3],
   ![0,8,2,4,1,6],
   ![0,8,2,6,1,3],
   ![0,8,3,5,4,1],
   ![0,8,4,2,6,1],
   ![0,8,5,3,1,4],
   ![0,8,6,2,3,1],
   ![0,8,7,1,3,4]]

theorem searchAt0_8 : coreSearchAtAB 0 8 = representatives0_8 := by decide +kernel

def representatives0_9 : List Core :=
  []

theorem searchAt0_9 : coreSearchAtAB 0 9 = representatives0_9 := by decide +kernel

def representatives0 : List Core := representatives0_0 ++ representatives0_1 ++ representatives0_2 ++ representatives0_3 ++ representatives0_4 ++ representatives0_5 ++ representatives0_6 ++ representatives0_7 ++ representatives0_8 ++ representatives0_9

theorem searchAt0 : coreSearchAt 0 = representatives0 := by
  simp [coreSearchAt, List.finRange_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    searchAt0_0, searchAt0_1, searchAt0_2, searchAt0_3, searchAt0_4, searchAt0_5, searchAt0_6, searchAt0_7, searchAt0_8, searchAt0_9, representatives0]

end ExactPath.TipGap
