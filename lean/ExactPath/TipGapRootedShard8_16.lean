import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_160 : GoodParent (rootedCodes8 160) := by decide +kernel
theorem rootedMoveValid8_160 : (rootedMoves8 160).Valid (rootedCodes8 160) 0 := by decide +kernel
theorem rootedHashPoint8_160 : rootedHash (rootedCodes8 160) = 2137445 := by decide +kernel

theorem rootedGoodPoint8_161 : GoodParent (rootedCodes8 161) := by decide +kernel
theorem rootedMoveValid8_161 : (rootedMoves8 161).Valid (rootedCodes8 161) 0 := by decide +kernel
theorem rootedHashPoint8_161 : rootedHash (rootedCodes8 161) = 7397 := by decide +kernel

theorem rootedGoodPoint8_162 : GoodParent (rootedCodes8 162) := by decide +kernel
theorem rootedMoveValid8_162 : (rootedMoves8 162).Valid (rootedCodes8 162) 0 := by decide +kernel
theorem rootedHashPoint8_162 : rootedHash (rootedCodes8 162) = 44101 := by decide +kernel

theorem rootedGoodPoint8_163 : GoodParent (rootedCodes8 163) := by decide +kernel
theorem rootedMoveValid8_163 : (rootedMoves8 163).Valid (rootedCodes8 163) 0 := by decide +kernel
theorem rootedHashPoint8_163 : rootedHash (rootedCodes8 163) = 3161285 := by decide +kernel

theorem rootedGoodPoint8_164 : GoodParent (rootedCodes8 164) := by decide +kernel
theorem rootedMoveValid8_164 : (rootedMoves8 164).Valid (rootedCodes8 164) 0 := by decide +kernel
theorem rootedHashPoint8_164 : rootedHash (rootedCodes8 164) = 108534725 := by decide +kernel

theorem rootedGoodPoint8_165 : GoodParent (rootedCodes8 165) := by decide +kernel
theorem rootedMoveValid8_165 : (rootedMoves8 165).Valid (rootedCodes8 165) 0 := by decide +kernel
theorem rootedHashPoint8_165 : rootedHash (rootedCodes8 165) = 4371988264901 := by decide +kernel

theorem rootedGoodPoint8_166 : GoodParent (rootedCodes8 166) := by decide +kernel
theorem rootedMoveValid8_166 : (rootedMoves8 166).Valid (rootedCodes8 166) 0 := by decide +kernel
theorem rootedHashPoint8_166 : rootedHash (rootedCodes8 166) = 3561 := by decide +kernel

theorem rootedGoodPoint8_167 : GoodParent (rootedCodes8 167) := by decide +kernel
theorem rootedMoveValid8_167 : (rootedMoves8 167).Valid (rootedCodes8 167) 0 := by decide +kernel
theorem rootedHashPoint8_167 : rootedHash (rootedCodes8 167) = 21317 := by decide +kernel

theorem rootedGoodPoint8_168 : GoodParent (rootedCodes8 168) := by decide +kernel
theorem rootedMoveValid8_168 : (rootedMoves8 168).Valid (rootedCodes8 168) 0 := by decide +kernel
theorem rootedHashPoint8_168 : rootedHash (rootedCodes8 168) = 2220101 := by decide +kernel

theorem rootedGoodPoint8_169 : GoodParent (rootedCodes8 169) := by decide +kernel
theorem rootedMoveValid8_169 : (rootedMoves8 169).Valid (rootedCodes8 169) 0 := by decide +kernel
theorem rootedHashPoint8_169 : rootedHash (rootedCodes8 169) = 111557 := by decide +kernel

end ExactPath.TipGap.Finite
