import ExactPath.TipGapInsertion

namespace ExactPath.TipGap
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def Obstructed (c : Core) : Prop :=
  (∀ (h : Fin 11) (t : Fin 12), ¬Sequential c h t) ∧
  (∀ h : Fin 11, ¬Joint c h (h.val+1) ∧ ¬Joint c (h.val+1) h)

instance (c : Core) : Decidable (Obstructed c) := by
  unfold Obstructed; infer_instance

theorem check0 : Obstructed ![0,5,1,3,4,2] := by decide +kernel
theorem check1 : Obstructed ![0,5,3,1,2,4] := by decide +kernel
theorem check2 : Obstructed ![0,6,1,3,2,5] := by decide +kernel
theorem check3 : Obstructed ![0,6,1,3,5,4] := by decide +kernel
theorem check4 : Obstructed ![0,6,1,5,3,2] := by decide +kernel
theorem check5 : Obstructed ![0,6,2,4,3,1] := by decide +kernel
theorem check6 : Obstructed ![0,6,3,1,4,5] := by decide +kernel
theorem check7 : Obstructed ![0,6,3,1,5,2] := by decide +kernel
theorem check8 : Obstructed ![0,6,4,2,1,3] := by decide +kernel
theorem check9 : Obstructed ![0,6,5,1,2,3] := by decide +kernel
theorem check10 : Obstructed ![0,8,1,7,4,3] := by decide +kernel
theorem check11 : Obstructed ![0,8,2,4,1,6] := by decide +kernel
theorem check12 : Obstructed ![0,8,2,6,1,3] := by decide +kernel
theorem check13 : Obstructed ![0,8,3,5,4,1] := by decide +kernel
theorem check14 : Obstructed ![0,8,4,2,6,1] := by decide +kernel
theorem check15 : Obstructed ![0,8,5,3,1,4] := by decide +kernel
theorem check16 : Obstructed ![0,8,6,2,3,1] := by decide +kernel
theorem check17 : Obstructed ![0,8,7,1,3,4] := by decide +kernel
theorem check18 : Obstructed ![1,9,0,4,3,6] := by decide +kernel
theorem check19 : Obstructed ![1,9,0,4,6,7] := by decide +kernel
theorem check20 : Obstructed ![1,9,0,8,7,2] := by decide +kernel
theorem check21 : Obstructed ![1,9,4,0,6,3] := by decide +kernel
theorem check22 : Obstructed ![1,9,4,0,7,6] := by decide +kernel
theorem check23 : Obstructed ![1,9,8,0,2,7] := by decide +kernel
theorem check24 : Obstructed ![9,4,8,6,5,7] := by decide +kernel
theorem check25 : Obstructed ![9,4,6,8,7,5] := by decide +kernel
theorem check26 : Obstructed ![9,3,8,6,7,4] := by decide +kernel
theorem check27 : Obstructed ![9,3,8,6,4,5] := by decide +kernel
theorem check28 : Obstructed ![9,3,8,4,6,7] := by decide +kernel
theorem check29 : Obstructed ![9,3,7,5,6,8] := by decide +kernel
theorem check30 : Obstructed ![9,3,6,8,5,4] := by decide +kernel
theorem check31 : Obstructed ![9,3,6,8,4,7] := by decide +kernel
theorem check32 : Obstructed ![9,3,5,7,8,6] := by decide +kernel
theorem check33 : Obstructed ![9,3,4,8,7,6] := by decide +kernel
theorem check34 : Obstructed ![9,1,8,2,5,6] := by decide +kernel
theorem check35 : Obstructed ![9,1,7,5,8,3] := by decide +kernel
theorem check36 : Obstructed ![9,1,7,3,8,6] := by decide +kernel
theorem check37 : Obstructed ![9,1,6,4,5,8] := by decide +kernel
theorem check38 : Obstructed ![9,1,5,7,3,8] := by decide +kernel
theorem check39 : Obstructed ![9,1,4,6,8,5] := by decide +kernel
theorem check40 : Obstructed ![9,1,3,7,6,8] := by decide +kernel
theorem check41 : Obstructed ![9,1,2,8,6,5] := by decide +kernel
theorem check42 : Obstructed ![8,0,9,5,6,3] := by decide +kernel
theorem check43 : Obstructed ![8,0,9,5,3,2] := by decide +kernel
theorem check44 : Obstructed ![8,0,9,1,2,7] := by decide +kernel
theorem check45 : Obstructed ![8,0,5,9,3,6] := by decide +kernel
theorem check46 : Obstructed ![8,0,5,9,2,3] := by decide +kernel
theorem check47 : Obstructed ![8,0,1,9,7,2] := by decide +kernel


end ExactPath.TipGap
