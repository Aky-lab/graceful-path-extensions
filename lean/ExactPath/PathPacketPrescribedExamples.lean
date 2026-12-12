import ExactPath.PathPacketSignedOffsets
import ExactPath.PathPacketAllLayoutsExamples

namespace ExactPath.QuotientPacket.PrescribedExamples
open LayoutCode.Examples
open SignedOffsets

-- Kernel reduction and compiled execution of signed, negative offset input.
example : anchor (fun _ : Fin 1 => (-3 : ℤ))=4 := by decide
example : base (fun _ : Fin 1 => (-3 : ℤ)) 0=5 := by decide
example : decideAt (fun _ : Fin 1 => (-3 : ℤ)) (⊥ : SimpleGraph (Fin 1))
    pointTree (fun _ _ => false) 4=true := by decide
example : decideAt (fun _ : Fin 1 => (-3 : ℤ)) (⊥ : SimpleGraph (Fin 1))
    pointTree (fun _ _ => false) 3=false := by decide
example : decideEventual (fun _ : Fin 1 => (-3 : ℤ)) (⊥ : SimpleGraph (Fin 1))
    pointTree (fun _ _ => false)=true := by decide

/-- info: true -/
#guard_msgs in
#eval decideEventual (fun _ : Fin 1 => (-3 : ℤ)) (⊥ : SimpleGraph (Fin 1))
  pointTree (fun _ _ => false)

/-- info: true -/
#guard_msgs in
#eval prescribedIndexedEventual (⊤ : SimpleGraph (Fin 2))
  OrderedPattern.Scheduling.IndexedExamples.edgeTree (fun _ => 2) (by decide)
  (fun u _ => u == 0)

end ExactPath.QuotientPacket.PrescribedExamples
