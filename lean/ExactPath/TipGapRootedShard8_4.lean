import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_40 : GoodParent (rootedCodes8 40) := by decide +kernel
theorem rootedMoveValid8_40 : (rootedMoves8 40).Valid (rootedCodes8 40) 0 := by decide +kernel
theorem rootedHashPoint8_40 : rootedHash (rootedCodes8 40) = 4485933 := by decide +kernel

theorem rootedGoodPoint8_41 : GoodParent (rootedCodes8 41) := by decide +kernel
theorem rootedMoveValid8_41 : (rootedMoves8 41).Valid (rootedCodes8 41) 0 := by decide +kernel
theorem rootedHashPoint8_41 : rootedHash (rootedCodes8 41) = 126292653 := by decide +kernel

theorem rootedGoodPoint8_42 : GoodParent (rootedCodes8 42) := by decide +kernel
theorem rootedMoveValid8_42 : (rootedMoves8 42).Valid (rootedCodes8 42) 0 := by decide +kernel
theorem rootedHashPoint8_42 : rootedHash (rootedCodes8 42) = 4420514660013 := by decide +kernel

theorem rootedGoodPoint8_43 : GoodParent (rootedCodes8 43) := by decide +kernel
theorem rootedMoveValid8_43 : (rootedMoves8 43).Valid (rootedCodes8 43) 0 := by decide +kernel
theorem rootedHashPoint8_43 : rootedHash (rootedCodes8 43) = 30008493 := by decide +kernel

theorem rootedGoodPoint8_44 : GoodParent (rootedCodes8 44) := by decide +kernel
theorem rootedMoveValid8_44 : (rootedMoves8 44).Valid (rootedCodes8 44) 0 := by decide +kernel
theorem rootedHashPoint8_44 : rootedHash (rootedCodes8 44) = 1537110445 := by decide +kernel

theorem rootedGoodPoint8_45 : GoodParent (rootedCodes8 45) := by decide +kernel
theorem rootedMoveValid8_45 : (rootedMoves8 45).Valid (rootedCodes8 45) 0 := by decide +kernel
theorem rootedHashPoint8_45 : rootedHash (rootedCodes8 45) = 9726651462573 := by decide +kernel

theorem rootedGoodPoint8_46 : GoodParent (rootedCodes8 46) := by decide +kernel
theorem rootedMoveValid8_46 : (rootedMoves8 46).Valid (rootedCodes8 46) 0 := by decide +kernel
theorem rootedHashPoint8_46 : rootedHash (rootedCodes8 46) = 11725606140686253 := by decide +kernel

theorem rootedGoodPoint8_47 : GoodParent (rootedCodes8 47) := by decide +kernel
theorem rootedMoveValid8_47 : (rootedMoves8 47).Valid (rootedCodes8 47) 0 := by decide +kernel
theorem rootedHashPoint8_47 : rootedHash (rootedCodes8 47) = 19113842599189892819591085 := by decide +kernel

theorem rootedGoodPoint8_48 : GoodParent (rootedCodes8 48) := by decide +kernel
theorem rootedMoveValid8_48 : (rootedMoves8 48).Valid (rootedCodes8 48) 0 := by decide +kernel
theorem rootedHashPoint8_48 : rootedHash (rootedCodes8 48) = 177 := by decide +kernel

theorem rootedGoodPoint8_49 : GoodParent (rootedCodes8 49) := by decide +kernel
theorem rootedMoveValid8_49 : (rootedMoves8 49).Valid (rootedCodes8 49) 0 := by decide +kernel
theorem rootedHashPoint8_49 : rootedHash (rootedCodes8 49) = 1521 := by decide +kernel

end ExactPath.TipGap.Finite
