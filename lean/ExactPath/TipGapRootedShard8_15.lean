import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_150 : GoodParent (rootedCodes8 150) := by decide +kernel
theorem rootedMoveValid8_150 : (rootedMoves8 150).Valid (rootedCodes8 150) 0 := by decide +kernel
theorem rootedHashPoint8_150 : rootedHash (rootedCodes8 150) = 108284937 := by decide +kernel

theorem rootedGoodPoint8_151 : GoodParent (rootedCodes8 151) := by decide +kernel
theorem rootedMoveValid8_151 : (rootedMoves8 151).Valid (rootedCodes8 151) 0 := by decide +kernel
theorem rootedHashPoint8_151 : rootedHash (rootedCodes8 151) = 4371938082825 := by decide +kernel

theorem rootedGoodPoint8_152 : GoodParent (rootedCodes8 152) := by decide +kernel
theorem rootedMoveValid8_152 : (rootedMoves8 152).Valid (rootedCodes8 152) 0 := by decide +kernel
theorem rootedHashPoint8_152 : rootedHash (rootedCodes8 152) = 393 := by decide +kernel

theorem rootedGoodPoint8_153 : GoodParent (rootedCodes8 153) := by decide +kernel
theorem rootedMoveValid8_153 : (rootedMoves8 153).Valid (rootedCodes8 153) 0 := by decide +kernel
theorem rootedHashPoint8_153 : rootedHash (rootedCodes8 153) = 1961 := by decide +kernel

theorem rootedGoodPoint8_154 : GoodParent (rootedCodes8 154) := by decide +kernel
theorem rootedMoveValid8_154 : (rootedMoves8 154).Valid (rootedCodes8 154) 0 := by decide +kernel
theorem rootedHashPoint8_154 : rootedHash (rootedCodes8 154) = 10601 := by decide +kernel

theorem rootedGoodPoint8_155 : GoodParent (rootedCodes8 155) := by decide +kernel
theorem rootedMoveValid8_155 : (rootedMoves8 155).Valid (rootedCodes8 155) 0 := by decide +kernel
theorem rootedHashPoint8_155 : rootedHash (rootedCodes8 155) = 2091113 := by decide +kernel

theorem rootedGoodPoint8_156 : GoodParent (rootedCodes8 156) := by decide +kernel
theorem rootedMoveValid8_156 : (rootedMoves8 156).Valid (rootedCodes8 156) 0 := by decide +kernel
theorem rootedHashPoint8_156 : rootedHash (rootedCodes8 156) = 1769 := by decide +kernel

theorem rootedGoodPoint8_157 : GoodParent (rootedCodes8 157) := by decide +kernel
theorem rootedMoveValid8_157 : (rootedMoves8 157).Valid (rootedCodes8 157) 0 := by decide +kernel
theorem rootedHashPoint8_157 : rootedHash (rootedCodes8 157) = 901 := by decide +kernel

theorem rootedGoodPoint8_158 : GoodParent (rootedCodes8 158) := by decide +kernel
theorem rootedMoveValid8_158 : (rootedMoves8 158).Valid (rootedCodes8 158) 0 := by decide +kernel
theorem rootedHashPoint8_158 : rootedHash (rootedCodes8 158) = 3365 := by decide +kernel

theorem rootedGoodPoint8_159 : GoodParent (rootedCodes8 159) := by decide +kernel
theorem rootedMoveValid8_159 : (rootedMoves8 159).Valid (rootedCodes8 159) 0 := by decide +kernel
theorem rootedHashPoint8_159 : rootedHash (rootedCodes8 159) = 13925 := by decide +kernel

end ExactPath.TipGap.Finite
