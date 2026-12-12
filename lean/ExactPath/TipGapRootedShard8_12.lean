import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_120 : GoodParent (rootedCodes8 120) := by decide +kernel
theorem rootedMoveValid8_120 : (rootedMoves8 120).Valid (rootedCodes8 120) 0 := by decide +kernel
theorem rootedHashPoint8_120 : rootedHash (rootedCodes8 120) = 237 := by decide +kernel

theorem rootedGoodPoint8_121 : GoodParent (rootedCodes8 121) := by decide +kernel
theorem rootedMoveValid8_121 : (rootedMoves8 121).Valid (rootedCodes8 121) 0 := by decide +kernel
theorem rootedHashPoint8_121 : rootedHash (rootedCodes8 121) = 1581 := by decide +kernel

theorem rootedGoodPoint8_122 : GoodParent (rootedCodes8 122) := by decide +kernel
theorem rootedMoveValid8_122 : (rootedMoves8 122).Valid (rootedCodes8 122) 0 := by decide +kernel
theorem rootedHashPoint8_122 : rootedHash (rootedCodes8 122) = 521 := by decide +kernel

theorem rootedGoodPoint8_123 : GoodParent (rootedCodes8 123) := by decide +kernel
theorem rootedMoveValid8_123 : (rootedMoves8 123).Valid (rootedCodes8 123) 0 := by decide +kernel
theorem rootedHashPoint8_123 : rootedHash (rootedCodes8 123) = 2537 := by decide +kernel

theorem rootedGoodPoint8_124 : GoodParent (rootedCodes8 124) := by decide +kernel
theorem rootedMoveValid8_124 : (rootedMoves8 124).Valid (rootedCodes8 124) 0 := by decide +kernel
theorem rootedHashPoint8_124 : rootedHash (rootedCodes8 124) = 12137 := by decide +kernel

theorem rootedGoodPoint8_125 : GoodParent (rootedCodes8 125) := by decide +kernel
theorem rootedMoveValid8_125 : (rootedMoves8 125).Valid (rootedCodes8 125) 0 := by decide +kernel
theorem rootedHashPoint8_125 : rootedHash (rootedCodes8 125) = 2114153 := by decide +kernel

theorem rootedGoodPoint8_126 : GoodParent (rootedCodes8 126) := by decide +kernel
theorem rootedMoveValid8_126 : (rootedMoves8 126).Valid (rootedCodes8 126) 0 := by decide +kernel
theorem rootedHashPoint8_126 : rootedHash (rootedCodes8 126) = 6121 := by decide +kernel

theorem rootedGoodPoint8_127 : GoodParent (rootedCodes8 127) := by decide +kernel
theorem rootedMoveValid8_127 : (rootedMoves8 127).Valid (rootedCodes8 127) 0 := by decide +kernel
theorem rootedHashPoint8_127 : rootedHash (rootedCodes8 127) = 40841 := by decide +kernel

theorem rootedGoodPoint8_128 : GoodParent (rootedCodes8 128) := by decide +kernel
theorem rootedMoveValid8_128 : (rootedMoves8 128).Valid (rootedCodes8 128) 0 := by decide +kernel
theorem rootedHashPoint8_128 : rootedHash (rootedCodes8 128) = 3132937 := by decide +kernel

theorem rootedGoodPoint8_129 : GoodParent (rootedCodes8 129) := by decide +kernel
theorem rootedMoveValid8_129 : (rootedMoves8 129).Valid (rootedCodes8 129) 0 := by decide +kernel
theorem rootedHashPoint8_129 : rootedHash (rootedCodes8 129) = 108368137 := by decide +kernel

end ExactPath.TipGap.Finite
