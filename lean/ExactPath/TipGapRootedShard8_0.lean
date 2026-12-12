import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_0 : GoodParent (rootedCodes8 0) := by decide +kernel
theorem rootedMoveValid8_0 : (rootedMoves8 0).Valid (rootedCodes8 0) 0 := by decide +kernel
theorem rootedHashPoint8_0 : rootedHash (rootedCodes8 0) = 33 := by decide +kernel

theorem rootedGoodPoint8_1 : GoodParent (rootedCodes8 1) := by decide +kernel
theorem rootedMoveValid8_1 : (rootedMoves8 1).Valid (rootedCodes8 1) 0 := by decide +kernel
theorem rootedHashPoint8_1 : rootedHash (rootedCodes8 1) = 61 := by decide +kernel

theorem rootedGoodPoint8_2 : GoodParent (rootedCodes8 2) := by decide +kernel
theorem rootedMoveValid8_2 : (rootedMoves8 2).Valid (rootedCodes8 2) 0 := by decide +kernel
theorem rootedHashPoint8_2 : rootedHash (rootedCodes8 2) = 121 := by decide +kernel

theorem rootedGoodPoint8_3 : GoodParent (rootedCodes8 3) := by decide +kernel
theorem rootedMoveValid8_3 : (rootedMoves8 3).Valid (rootedCodes8 3) 0 := by decide +kernel
theorem rootedHashPoint8_3 : rootedHash (rootedCodes8 3) = 1465 := by decide +kernel

theorem rootedGoodPoint8_4 : GoodParent (rootedCodes8 4) := by decide +kernel
theorem rootedMoveValid8_4 : (rootedMoves8 4).Valid (rootedCodes8 4) 0 := by decide +kernel
theorem rootedHashPoint8_4 : rootedHash (rootedCodes8 4) = 89 := by decide +kernel

theorem rootedGoodPoint8_5 : GoodParent (rootedCodes8 5) := by decide +kernel
theorem rootedMoveValid8_5 : (rootedMoves8 5).Valid (rootedCodes8 5) 0 := by decide +kernel
theorem rootedHashPoint8_5 : rootedHash (rootedCodes8 5) = 213 := by decide +kernel

theorem rootedGoodPoint8_6 : GoodParent (rootedCodes8 6) := by decide +kernel
theorem rootedMoveValid8_6 : (rootedMoves8 6).Valid (rootedCodes8 6) 0 := by decide +kernel
theorem rootedHashPoint8_6 : rootedHash (rootedCodes8 6) = 1781 := by decide +kernel

theorem rootedGoodPoint8_7 : GoodParent (rootedCodes8 7) := by decide +kernel
theorem rootedMoveValid8_7 : (rootedMoves8 7).Valid (rootedCodes8 7) 0 := by decide +kernel
theorem rootedHashPoint8_7 : rootedHash (rootedCodes8 7) = 10421 := by decide +kernel

theorem rootedGoodPoint8_8 : GoodParent (rootedCodes8 8) := by decide +kernel
theorem rootedMoveValid8_8 : (rootedMoves8 8).Valid (rootedCodes8 8) 0 := by decide +kernel
theorem rootedHashPoint8_8 : rootedHash (rootedCodes8 8) = 2090933 := by decide +kernel

theorem rootedGoodPoint8_9 : GoodParent (rootedCodes8 9) := by decide +kernel
theorem rootedMoveValid8_9 : (rootedMoves8 9).Valid (rootedCodes8 9) 0 := by decide +kernel
theorem rootedHashPoint8_9 : rootedHash (rootedCodes8 9) = 149 := by decide +kernel

end ExactPath.TipGap.Finite
