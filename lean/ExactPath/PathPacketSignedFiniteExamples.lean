import ExactPath.PathPacketSignedFinite
import ExactPath.PathPacketAllLayoutsExamples

namespace ExactPath.QuotientPacket.SignedFiniteExamples
open LayoutCode.Examples SignedOffsets

-- The conservative anchor is not a restriction of the exact finite API.
example : anchor (fun _ : Fin 1 => (2 : ℤ))=3 := by decide
example : decideAt (fun _ : Fin 1 => (2 : ℤ)) (⊥ : SimpleGraph (Fin 1))
    pointTree (fun _ _ => false) 0=false := by decide
example : decidePhysicalAt (fun _ : Fin 1 => (2 : ℤ)) (⊥ : SimpleGraph (Fin 1))
    pointTree (fun _ _ => false) 0=true := by decide

-- Inputs that have not yet reached two vertices are rejected exactly.
example : decidePhysicalAt (fun _ : Fin 1 => (-3 : ℤ)) (⊥ : SimpleGraph (Fin 1))
    pointTree (fun _ _ => false) 2=false := by decide
example : decidePhysicalAt (fun _ : Fin 1 => (-3 : ℤ)) (⊥ : SimpleGraph (Fin 1))
    pointTree (fun _ _ => false) 3=true := by decide

/-- info: true -/
#guard_msgs in
#eval decidePhysicalAt (fun _ : Fin 1 => (2 : ℤ)) (⊥ : SimpleGraph (Fin 1))
  pointTree (fun _ _ => false) 0

end ExactPath.QuotientPacket.SignedFiniteExamples
