import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_180 : GoodParent (rootedCodes8 180) := by decide +kernel
theorem rootedMoveValid8_180 : (rootedMoves8 180).Valid (rootedCodes8 180) 0 := by decide +kernel
theorem rootedHashPoint8_180 : rootedHash (rootedCodes8 180) = 2092681 := by decide +kernel

theorem rootedGoodPoint8_181 : GoodParent (rootedCodes8 181) := by decide +kernel
theorem rootedMoveValid8_181 : (rootedMoves8 181).Valid (rootedCodes8 181) 0 := by decide +kernel
theorem rootedHashPoint8_181 : rootedHash (rootedCodes8 181) = 12997 := by decide +kernel

theorem rootedGoodPoint8_182 : GoodParent (rootedCodes8 182) := by decide +kernel
theorem rootedMoveValid8_182 : (rootedMoves8 182).Valid (rootedCodes8 182) 0 := by decide +kernel
theorem rootedHashPoint8_182 : rootedHash (rootedCodes8 182) = 56645 := by decide +kernel

theorem rootedGoodPoint8_183 : GoodParent (rootedCodes8 183) := by decide +kernel
theorem rootedMoveValid8_183 : (rootedMoves8 183).Valid (rootedCodes8 183) 0 := by decide +kernel
theorem rootedHashPoint8_183 : rootedHash (rootedCodes8 183) = 3261637 := by decide +kernel

theorem rootedGoodPoint8_184 : GoodParent (rootedCodes8 184) := by decide +kernel
theorem rootedMoveValid8_184 : (rootedMoves8 184).Valid (rootedCodes8 184) 0 := by decide +kernel
theorem rootedHashPoint8_184 : rootedHash (rootedCodes8 184) = 109118917 := by decide +kernel

theorem rootedGoodPoint8_185 : GoodParent (rootedCodes8 185) := by decide +kernel
theorem rootedMoveValid8_185 : (rootedMoves8 185).Valid (rootedCodes8 185) 0 := by decide +kernel
theorem rootedHashPoint8_185 : rootedHash (rootedCodes8 185) = 4372105357765 := by decide +kernel

theorem rootedGoodPoint8_186 : GoodParent (rootedCodes8 186) := by decide +kernel
theorem rootedMoveValid8_186 : (rootedMoves8 186).Valid (rootedCodes8 186) 0 := by decide +kernel
theorem rootedHashPoint8_186 : rootedHash (rootedCodes8 186) = 12681 := by decide +kernel

theorem rootedGoodPoint8_187 : GoodParent (rootedCodes8 187) := by decide +kernel
theorem rootedMoveValid8_187 : (rootedMoves8 187).Valid (rootedCodes8 187) 0 := by decide +kernel
theorem rootedHashPoint8_187 : rootedHash (rootedCodes8 187) = 42437 := by decide +kernel

theorem rootedGoodPoint8_188 : GoodParent (rootedCodes8 188) := by decide +kernel
theorem rootedMoveValid8_188 : (rootedMoves8 188).Valid (rootedCodes8 188) 0 := by decide +kernel
theorem rootedHashPoint8_188 : rootedHash (rootedCodes8 188) = 2402501 := by decide +kernel

theorem rootedGoodPoint8_189 : GoodParent (rootedCodes8 189) := by decide +kernel
theorem rootedMoveValid8_189 : (rootedMoves8 189).Valid (rootedCodes8 189) 0 := by decide +kernel
theorem rootedHashPoint8_189 : rootedHash (rootedCodes8 189) = 240101 := by decide +kernel

end ExactPath.TipGap.Finite
