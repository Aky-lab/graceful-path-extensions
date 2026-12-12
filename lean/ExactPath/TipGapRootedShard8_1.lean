import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_10 : GoodParent (rootedCodes8 10) := by decide +kernel
theorem rootedMoveValid8_10 : (rootedMoves8 10).Valid (rootedCodes8 10) 0 := by decide +kernel
theorem rootedHashPoint8_10 : rootedHash (rootedCodes8 10) = 1493 := by decide +kernel

theorem rootedGoodPoint8_11 : GoodParent (rootedCodes8 11) := by decide +kernel
theorem rootedMoveValid8_11 : (rootedMoves8 11).Valid (rootedCodes8 11) 0 := by decide +kernel
theorem rootedHashPoint8_11 : rootedHash (rootedCodes8 11) = 337 := by decide +kernel

theorem rootedGoodPoint8_12 : GoodParent (rootedCodes8 12) := by decide +kernel
theorem rootedMoveValid8_12 : (rootedMoves8 12).Valid (rootedCodes8 12) 0 := by decide +kernel
theorem rootedHashPoint8_12 : rootedHash (rootedCodes8 12) = 2129 := by decide +kernel

theorem rootedGoodPoint8_13 : GoodParent (rootedCodes8 13) := by decide +kernel
theorem rootedMoveValid8_13 : (rootedMoves8 13).Valid (rootedCodes8 13) 0 := by decide +kernel
theorem rootedHashPoint8_13 : rootedHash (rootedCodes8 13) = 11249 := by decide +kernel

theorem rootedGoodPoint8_14 : GoodParent (rootedCodes8 14) := by decide +kernel
theorem rootedMoveValid8_14 : (rootedMoves8 14).Valid (rootedCodes8 14) 0 := by decide +kernel
theorem rootedHashPoint8_14 : rootedHash (rootedCodes8 14) = 2102513 := by decide +kernel

theorem rootedGoodPoint8_15 : GoodParent (rootedCodes8 15) := by decide +kernel
theorem rootedMoveValid8_15 : (rootedMoves8 15).Valid (rootedCodes8 15) 0 := by decide +kernel
theorem rootedHashPoint8_15 : rootedHash (rootedCodes8 15) = 5489 := by decide +kernel

theorem rootedGoodPoint8_16 : GoodParent (rootedCodes8 16) := by decide +kernel
theorem rootedMoveValid8_16 : (rootedMoves8 16).Valid (rootedCodes8 16) 0 := by decide +kernel
theorem rootedHashPoint8_16 : rootedHash (rootedCodes8 16) = 39217 := by decide +kernel

theorem rootedGoodPoint8_17 : GoodParent (rootedCodes8 17) := by decide +kernel
theorem rootedMoveValid8_17 : (rootedMoves8 17).Valid (rootedCodes8 17) 0 := by decide +kernel
theorem rootedHashPoint8_17 : rootedHash (rootedCodes8 17) = 3118769 := by decide +kernel

theorem rootedGoodPoint8_18 : GoodParent (rootedCodes8 18) := by decide +kernel
theorem rootedMoveValid8_18 : (rootedMoves8 18).Valid (rootedCodes8 18) 0 := by decide +kernel
theorem rootedHashPoint8_18 : rootedHash (rootedCodes8 18) = 108284849 := by decide +kernel

theorem rootedGoodPoint8_19 : GoodParent (rootedCodes8 19) := by decide +kernel
theorem rootedMoveValid8_19 : (rootedMoves8 19).Valid (rootedCodes8 19) 0 := by decide +kernel
theorem rootedHashPoint8_19 : rootedHash (rootedCodes8 19) = 4371938082737 := by decide +kernel

end ExactPath.TipGap.Finite
