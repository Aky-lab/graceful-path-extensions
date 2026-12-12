import ExactPath.TipGapBase

namespace ExactPath.TipGap
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem middle2BC0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![2,0,9,x,y,z] := by decide +kernel
theorem middle2BC1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![2,9,0,x,y,z] := by decide +kernel
theorem middle2BD0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![2,0,x,9,y,z] := by decide +kernel
theorem middle2BD1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![2,9,x,0,y,z] := by decide +kernel
theorem middle2Cu0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![2,x,0,y,9,z] := by decide +kernel
theorem middle2Cu1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![2,x,9,y,0,z] := by decide +kernel
theorem middle2Dr0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![2,x,y,0,z,9] := by decide +kernel
theorem middle2Dr1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![2,x,y,9,z,0] := by decide +kernel
theorem middle3BC0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![3,0,9,x,y,z] := by decide +kernel
theorem middle3BC1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![3,9,0,x,y,z] := by decide +kernel
theorem middle3BD0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![3,0,x,9,y,z] := by decide +kernel
theorem middle3BD1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![3,9,x,0,y,z] := by decide +kernel
theorem middle3Cu0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![3,x,0,y,9,z] := by decide +kernel
theorem middle3Cu1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![3,x,9,y,0,z] := by decide +kernel
theorem middle3Dr0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![3,x,y,0,z,9] := by decide +kernel
theorem middle3Dr1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![3,x,y,9,z,0] := by decide +kernel
theorem middle4BC0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![4,0,9,x,y,z] := by decide +kernel
theorem middle4BC1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![4,9,0,x,y,z] := by decide +kernel
theorem middle4BD0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![4,0,x,9,y,z] := by decide +kernel
theorem middle4BD1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![4,9,x,0,y,z] := by decide +kernel
theorem middle4Cu0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![4,x,0,y,9,z] := by decide +kernel
theorem middle4Cu1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![4,x,9,y,0,z] := by decide +kernel
theorem middle4Dr0 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![4,x,y,0,z,9] := by decide +kernel
theorem middle4Dr1 : ∀ (x y z : Fin 10), ¬ CoreGraceful ![4,x,y,9,z,0] := by decide +kernel


end ExactPath.TipGap
