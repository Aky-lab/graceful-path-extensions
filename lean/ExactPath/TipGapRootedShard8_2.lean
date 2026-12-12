import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_20 : GoodParent (rootedCodes8 20) := by decide +kernel
theorem rootedMoveValid8_20 : (rootedMoves8 20).Valid (rootedCodes8 20) 0 := by decide +kernel
theorem rootedHashPoint8_20 : rootedHash (rootedCodes8 20) = 117 := by decide +kernel

theorem rootedGoodPoint8_21 : GoodParent (rootedCodes8 21) := by decide +kernel
theorem rootedMoveValid8_21 : (rootedMoves8 21).Valid (rootedCodes8 21) 0 := by decide +kernel
theorem rootedHashPoint8_21 : rootedHash (rootedCodes8 21) = 241 := by decide +kernel

theorem rootedGoodPoint8_22 : GoodParent (rootedCodes8 22) := by decide +kernel
theorem rootedMoveValid8_22 : (rootedMoves8 22).Valid (rootedCodes8 22) 0 := by decide +kernel
theorem rootedHashPoint8_22 : rootedHash (rootedCodes8 22) = 1809 := by decide +kernel

theorem rootedGoodPoint8_23 : GoodParent (rootedCodes8 23) := by decide +kernel
theorem rootedMoveValid8_23 : (rootedMoves8 23).Valid (rootedCodes8 23) 0 := by decide +kernel
theorem rootedHashPoint8_23 : rootedHash (rootedCodes8 23) = 10449 := by decide +kernel

theorem rootedGoodPoint8_24 : GoodParent (rootedCodes8 24) := by decide +kernel
theorem rootedMoveValid8_24 : (rootedMoves8 24).Valid (rootedCodes8 24) 0 := by decide +kernel
theorem rootedHashPoint8_24 : rootedHash (rootedCodes8 24) = 2090961 := by decide +kernel

theorem rootedGoodPoint8_25 : GoodParent (rootedCodes8 25) := by decide +kernel
theorem rootedMoveValid8_25 : (rootedMoves8 25).Valid (rootedCodes8 25) 0 := by decide +kernel
theorem rootedHashPoint8_25 : rootedHash (rootedCodes8 25) = 209 := by decide +kernel

theorem rootedGoodPoint8_26 : GoodParent (rootedCodes8 26) := by decide +kernel
theorem rootedMoveValid8_26 : (rootedMoves8 26).Valid (rootedCodes8 26) 0 := by decide +kernel
theorem rootedHashPoint8_26 : rootedHash (rootedCodes8 26) = 1553 := by decide +kernel

theorem rootedGoodPoint8_27 : GoodParent (rootedCodes8 27) := by decide +kernel
theorem rootedMoveValid8_27 : (rootedMoves8 27).Valid (rootedCodes8 27) 0 := by decide +kernel
theorem rootedHashPoint8_27 : rootedHash (rootedCodes8 27) = 493 := by decide +kernel

theorem rootedGoodPoint8_28 : GoodParent (rootedCodes8 28) := by decide +kernel
theorem rootedMoveValid8_28 : (rootedMoves8 28).Valid (rootedCodes8 28) 0 := by decide +kernel
theorem rootedHashPoint8_28 : rootedHash (rootedCodes8 28) = 2509 := by decide +kernel

theorem rootedGoodPoint8_29 : GoodParent (rootedCodes8 29) := by decide +kernel
theorem rootedMoveValid8_29 : (rootedMoves8 29).Valid (rootedCodes8 29) 0 := by decide +kernel
theorem rootedHashPoint8_29 : rootedHash (rootedCodes8 29) = 12109 := by decide +kernel

end ExactPath.TipGap.Finite
