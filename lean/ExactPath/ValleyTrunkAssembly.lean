import ExactPath.ValleyTrunkModel
import ExactPath.ValleyTrunkReindex

namespace ExactPath.ValleyPattern
namespace TrunkFlatData

def extend (D : TrunkFlatData) (s : TrunkArmStep) : TrunkFlatData :=
  if s.trunkLength=1 then D.plant s.sideLength
  else (D.append (s.trunkLength-1)).plant s.sideLength

@[simp] theorem extend_total (D : TrunkFlatData) (s : TrunkArmStep) :
    (D.extend s).total = D.total+s.trunkLength := by
  have hp := s.trunkPositive
  unfold extend
  split_ifs <;> dsimp [plant,append] <;> omega

@[simp] theorem extend_specs (D : TrunkFlatData) (s : TrunkArmStep) :
    (D.extend s).specs = (D.total+s.trunkLength,s.sideLength)::D.specs := by
  have hp := s.trunkPositive
  unfold extend
  split_ifs <;> dsimp [plant,append] <;> congr 2 <;> omega

noncomputable def RootIso.extend {R : ChainRoot} {D : TrunkFlatData}
    (F : RootIso R D) (s : TrunkArmStep) : RootIso (extendTrunk R s) (D.extend s) := by
  unfold extendTrunk TrunkFlatData.extend
  split_ifs with h
  · exact F.plant s.sideLength
  · exact (F.append (s.trunkLength-1) (by have := s.trunkPositive; omega)).plant s.sideLength

def prescribed : TrunkFlatData → List TrunkArmStep → TrunkFlatData
  | D,[] => D
  | D,s::ss => prescribed (D.extend s) ss

noncomputable def RootIso.prescribed {R : ChainRoot} {D : TrunkFlatData}
    (F : RootIso R D) (ss : List TrunkArmStep) :
    RootIso (prescribedTrunk R ss) (D.prescribed ss) := by
  induction ss generalizing R D with
  | nil => exact F
  | cons s ss ih => exact ih (F.extend s)

theorem prescribed_total (D : TrunkFlatData) (ss : List TrunkArmStep) :
    (D.prescribed ss).total = D.total+(ss.map TrunkArmStep.trunkLength).sum := by
  induction ss generalizing D with
  | nil => simp [prescribed]
  | cons s ss ih => simp [prescribed,ih,Nat.add_assoc]

end TrunkFlatData

/-- Actual arm positions and side lengths obtained by accumulating precisely
the specified trunk links. The terminal numerical valley width is absent. -/
def trunkSpecs : ℕ → List TrunkArmStep → List (ℕ × ℕ)
  | _,[] => []
  | position,s::ss => (position+s.trunkLength,s.sideLength)::trunkSpecs (position+s.trunkLength) ss

namespace TrunkFlatData

theorem prescribed_specs (D : TrunkFlatData) (ss : List TrunkArmStep) (p : ℕ × ℕ) :
    p ∈ (D.prescribed ss).specs ↔ p ∈ D.specs ∨ p ∈ trunkSpecs D.total ss := by
  induction ss generalizing D with
  | nil => simp [prescribed,trunkSpecs]
  | cons s ss ih =>
    simp only [prescribed,ih,extend_specs,extend_total,trunkSpecs,List.mem_cons]
    tauto

/-- The canonical numerical model of the exact target graph. -/
def full (left firstSide : ℕ) (ss : List TrunkArmStep) (right : ℕ) : TrunkFlatData :=
  ((((initial left).plant firstSide).prescribed ss).append right)

noncomputable def fullIso (left firstSide : ℕ) (ss : List TrunkArmStep) (right : ℕ)
    (hl : 0 < left) (hr : 0 < right) :
    RootIso (attachExterior (prescribedTrunk
      (plantJunction (initialExterior left hl) firstSide) ss) right hr)
      (full left firstSide ss right) :=
  ((((initialIso left hl).plant firstSide).prescribed ss).append right hr)

theorem full_total (left firstSide : ℕ) (ss : List TrunkArmStep) (right : ℕ)
    (hl : 0 < left) :
    (full left firstSide ss right).total =
      left+(ss.map TrunkArmStep.trunkLength).sum+right := by
  change (((initial left).plant firstSide).prescribed ss).total+right=_
  rw [prescribed_total]
  dsimp [plant,initial]
  omega

theorem full_specs (left firstSide : ℕ) (ss : List TrunkArmStep) (right : ℕ)
    (hl : 0 < left) (p : ℕ × ℕ) :
    p ∈ (full left firstSide ss right).specs ↔
      p ∈ (left,firstSide)::trunkSpecs left ss := by
  change p ∈ (((initial left).plant firstSide).prescribed ss).specs ↔ _
  rw [prescribed_specs]
  have he : left-1+1=left := by omega
  simp [plant,initial,he]

end TrunkFlatData
end ExactPath.ValleyPattern
