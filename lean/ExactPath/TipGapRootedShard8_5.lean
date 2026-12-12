import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_50 : GoodParent (rootedCodes8 50) := by decide +kernel
theorem rootedMoveValid8_50 : (rootedMoves8 50).Valid (rootedCodes8 50) 0 := by decide +kernel
theorem rootedHashPoint8_50 : rootedHash (rootedCodes8 50) = 365 := by decide +kernel

theorem rootedGoodPoint8_51 : GoodParent (rootedCodes8 51) := by decide +kernel
theorem rootedMoveValid8_51 : (rootedMoves8 51).Valid (rootedCodes8 51) 0 := by decide +kernel
theorem rootedHashPoint8_51 : rootedHash (rootedCodes8 51) = 2157 := by decide +kernel

theorem rootedGoodPoint8_52 : GoodParent (rootedCodes8 52) := by decide +kernel
theorem rootedMoveValid8_52 : (rootedMoves8 52).Valid (rootedCodes8 52) 0 := by decide +kernel
theorem rootedHashPoint8_52 : rootedHash (rootedCodes8 52) = 11277 := by decide +kernel

theorem rootedGoodPoint8_53 : GoodParent (rootedCodes8 53) := by decide +kernel
theorem rootedMoveValid8_53 : (rootedMoves8 53).Valid (rootedCodes8 53) 0 := by decide +kernel
theorem rootedHashPoint8_53 : rootedHash (rootedCodes8 53) = 2102541 := by decide +kernel

theorem rootedGoodPoint8_54 : GoodParent (rootedCodes8 54) := by decide +kernel
theorem rootedMoveValid8_54 : (rootedMoves8 54).Valid (rootedCodes8 54) 0 := by decide +kernel
theorem rootedHashPoint8_54 : rootedHash (rootedCodes8 54) = 5517 := by decide +kernel

theorem rootedGoodPoint8_55 : GoodParent (rootedCodes8 55) := by decide +kernel
theorem rootedMoveValid8_55 : (rootedMoves8 55).Valid (rootedCodes8 55) 0 := by decide +kernel
theorem rootedHashPoint8_55 : rootedHash (rootedCodes8 55) = 39245 := by decide +kernel

theorem rootedGoodPoint8_56 : GoodParent (rootedCodes8 56) := by decide +kernel
theorem rootedMoveValid8_56 : (rootedMoves8 56).Valid (rootedCodes8 56) 0 := by decide +kernel
theorem rootedHashPoint8_56 : rootedHash (rootedCodes8 56) = 3118797 := by decide +kernel

theorem rootedGoodPoint8_57 : GoodParent (rootedCodes8 57) := by decide +kernel
theorem rootedMoveValid8_57 : (rootedMoves8 57).Valid (rootedCodes8 57) 0 := by decide +kernel
theorem rootedHashPoint8_57 : rootedHash (rootedCodes8 57) = 108284877 := by decide +kernel

theorem rootedGoodPoint8_58 : GoodParent (rootedCodes8 58) := by decide +kernel
theorem rootedMoveValid8_58 : (rootedMoves8 58).Valid (rootedCodes8 58) 0 := by decide +kernel
theorem rootedHashPoint8_58 : rootedHash (rootedCodes8 58) = 4371938082765 := by decide +kernel

theorem rootedGoodPoint8_59 : GoodParent (rootedCodes8 59) := by decide +kernel
theorem rootedMoveValid8_59 : (rootedMoves8 59).Valid (rootedCodes8 59) 0 := by decide +kernel
theorem rootedHashPoint8_59 : rootedHash (rootedCodes8 59) = 301 := by decide +kernel

end ExactPath.TipGap.Finite
