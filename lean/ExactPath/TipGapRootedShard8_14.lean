import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_140 : GoodParent (rootedCodes8 140) := by decide +kernel
theorem rootedMoveValid8_140 : (rootedMoves8 140).Valid (rootedCodes8 140) 0 := by decide +kernel
theorem rootedHashPoint8_140 : rootedHash (rootedCodes8 140) = 9726651462601 := by decide +kernel

theorem rootedGoodPoint8_141 : GoodParent (rootedCodes8 141) := by decide +kernel
theorem rootedMoveValid8_141 : (rootedMoves8 141).Valid (rootedCodes8 141) 0 := by decide +kernel
theorem rootedHashPoint8_141 : rootedHash (rootedCodes8 141) = 11725606140686281 := by decide +kernel

theorem rootedGoodPoint8_142 : GoodParent (rootedCodes8 142) := by decide +kernel
theorem rootedMoveValid8_142 : (rootedMoves8 142).Valid (rootedCodes8 142) 0 := by decide +kernel
theorem rootedHashPoint8_142 : rootedHash (rootedCodes8 142) = 19113842599189892819591113 := by decide +kernel

theorem rootedGoodPoint8_143 : GoodParent (rootedCodes8 143) := by decide +kernel
theorem rootedMoveValid8_143 : (rootedMoves8 143).Valid (rootedCodes8 143) 0 := by decide +kernel
theorem rootedHashPoint8_143 : rootedHash (rootedCodes8 143) = 425 := by decide +kernel

theorem rootedGoodPoint8_144 : GoodParent (rootedCodes8 144) := by decide +kernel
theorem rootedMoveValid8_144 : (rootedMoves8 144).Valid (rootedCodes8 144) 0 := by decide +kernel
theorem rootedHashPoint8_144 : rootedHash (rootedCodes8 144) = 2217 := by decide +kernel

theorem rootedGoodPoint8_145 : GoodParent (rootedCodes8 145) := by decide +kernel
theorem rootedMoveValid8_145 : (rootedMoves8 145).Valid (rootedCodes8 145) 0 := by decide +kernel
theorem rootedHashPoint8_145 : rootedHash (rootedCodes8 145) = 11337 := by decide +kernel

theorem rootedGoodPoint8_146 : GoodParent (rootedCodes8 146) := by decide +kernel
theorem rootedMoveValid8_146 : (rootedMoves8 146).Valid (rootedCodes8 146) 0 := by decide +kernel
theorem rootedHashPoint8_146 : rootedHash (rootedCodes8 146) = 2102601 := by decide +kernel

theorem rootedGoodPoint8_147 : GoodParent (rootedCodes8 147) := by decide +kernel
theorem rootedMoveValid8_147 : (rootedMoves8 147).Valid (rootedCodes8 147) 0 := by decide +kernel
theorem rootedHashPoint8_147 : rootedHash (rootedCodes8 147) = 5577 := by decide +kernel

theorem rootedGoodPoint8_148 : GoodParent (rootedCodes8 148) := by decide +kernel
theorem rootedMoveValid8_148 : (rootedMoves8 148).Valid (rootedCodes8 148) 0 := by decide +kernel
theorem rootedHashPoint8_148 : rootedHash (rootedCodes8 148) = 39305 := by decide +kernel

theorem rootedGoodPoint8_149 : GoodParent (rootedCodes8 149) := by decide +kernel
theorem rootedMoveValid8_149 : (rootedMoves8 149).Valid (rootedCodes8 149) 0 := by decide +kernel
theorem rootedHashPoint8_149 : rootedHash (rootedCodes8 149) = 3118857 := by decide +kernel

end ExactPath.TipGap.Finite
