import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_240 : GoodParent (rootedCodes8 240) := by decide +kernel
theorem rootedMoveValid8_240 : (rootedMoves8 240).Valid (rootedCodes8 240) 0 := by decide +kernel
theorem rootedHashPoint8_240 : rootedHash (rootedCodes8 240) = 9904099938085 := by decide +kernel

theorem rootedGoodPoint8_241 : GoodParent (rootedCodes8 241) := by decide +kernel
theorem rootedMoveValid8_241 : (rootedMoves8 241).Valid (rootedCodes8 241) 0 := by decide +kernel
theorem rootedHashPoint8_241 : rootedHash (rootedCodes8 241) = 11761705728154405 := by decide +kernel

theorem rootedGoodPoint8_242 : GoodParent (rootedCodes8 242) := by decide +kernel
theorem rootedMoveValid8_242 : (rootedMoves8 242).Valid (rootedCodes8 242) 0 := by decide +kernel
theorem rootedHashPoint8_242 : rootedHash (rootedCodes8 242) = 19114135124517747158600485 := by decide +kernel

theorem rootedGoodPoint8_243 : GoodParent (rootedCodes8 243) := by decide +kernel
theorem rootedMoveValid8_243 : (rootedMoves8 243).Valid (rootedCodes8 243) 0 := by decide +kernel
theorem rootedHashPoint8_243 : rootedHash (rootedCodes8 243) = 10304101 := by decide +kernel

theorem rootedGoodPoint8_244 : GoodParent (rootedCodes8 244) := by decide +kernel
theorem rootedMoveValid8_244 : (rootedMoves8 244).Valid (rootedCodes8 244) 0 := by decide +kernel
theorem rootedHashPoint8_244 : rootedHash (rootedCodes8 244) = 406667557 := by decide +kernel

theorem rootedGoodPoint8_245 : GoodParent (rootedCodes8 245) := by decide +kernel
theorem rootedMoveValid8_245 : (rootedMoves8 245).Valid (rootedCodes8 245) 0 := by decide +kernel
theorem rootedHashPoint8_245 : rootedHash (rootedCodes8 245) = 4876138407205 := by decide +kernel

theorem rootedGoodPoint8_246 : GoodParent (rootedCodes8 246) := by decide +kernel
theorem rootedMoveValid8_246 : (rootedMoves8 246).Valid (rootedCodes8 246) 0 := by decide +kernel
theorem rootedHashPoint8_246 : rootedHash (rootedCodes8 246) = 11859645605 := by decide +kernel

theorem rootedGoodPoint8_247 : GoodParent (rootedCodes8 247) := by decide +kernel
theorem rootedMoveValid8_247 : (rootedMoves8 247).Valid (rootedCodes8 247) 0 := by decide +kernel
theorem rootedHashPoint8_247 : rootedHash (rootedCodes8 247) = 20275982328997 := by decide +kernel

theorem rootedGoodPoint8_248 : GoodParent (rootedCodes8 248) := by decide +kernel
theorem rootedMoveValid8_248 : (rootedMoves8 248).Valid (rootedCodes8 248) 0 := by decide +kernel
theorem rootedHashPoint8_248 : rootedHash (rootedCodes8 248) = 15972552988744357 := by decide +kernel

theorem rootedGoodPoint8_249 : GoodParent (rootedCodes8 249) := by decide +kernel
theorem rootedMoveValid8_249 : (rootedMoves8 249).Valid (rootedCodes8 249) 0 := by decide +kernel
theorem rootedHashPoint8_249 : rootedHash (rootedCodes8 249) = 19541098566006950792481445 := by decide +kernel

end ExactPath.TipGap.Finite
