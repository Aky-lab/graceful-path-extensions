import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_250 : GoodParent (rootedCodes8 250) := by decide +kernel
theorem rootedMoveValid8_250 : (rootedMoves8 250).Valid (rootedCodes8 250) 0 := by decide +kernel
theorem rootedHashPoint8_250 : rootedHash (rootedCodes8 250) = 903142298010277 := by decide +kernel

theorem rootedGoodPoint8_251 : GoodParent (rootedCodes8 251) := by decide +kernel
theorem rootedMoveValid8_251 : (rootedMoves8 251).Valid (rootedCodes8 251) 0 := by decide +kernel
theorem rootedHashPoint8_251 : rootedHash (rootedCodes8 251) = 2363672869410506405 := by decide +kernel

theorem rootedGoodPoint8_252 : GoodParent (rootedCodes8 252) := by decide +kernel
theorem rootedMoveValid8_252 : (rootedMoves8 252).Valid (rootedCodes8 252) 0 := by decide +kernel
theorem rootedHashPoint8_252 : rootedHash (rootedCodes8 252) = 94608234036324059668721317 := by decide +kernel

theorem rootedGoodPoint8_253 : GoodParent (rootedCodes8 253) := by decide +kernel
theorem rootedMoveValid8_253 : (rootedMoves8 253).Valid (rootedCodes8 253) 0 := by decide +kernel
theorem rootedHashPoint8_253 : rootedHash (rootedCodes8 253) = 137489859681785908217234751381157 := by decide +kernel

theorem rootedGoodPoint8_254 : GoodParent (rootedCodes8 254) := by decide +kernel
theorem rootedMoveValid8_254 : (rootedMoves8 254).Valid (rootedCodes8 254) 0 := by decide +kernel
theorem rootedHashPoint8_254 : rootedHash (rootedCodes8 254) = 365338978907943270311592291957196904273816455421605 := by decide +kernel

theorem rootedGoodPoint8_255 : GoodParent (rootedCodes8 255) := by decide +kernel
theorem rootedMoveValid8_255 : (rootedMoves8 255).Valid (rootedCodes8 255) 0 := by decide +kernel
theorem rootedHashPoint8_255 : rootedHash (rootedCodes8 255) = 4181833 := by decide +kernel

theorem rootedGoodPoint8_256 : GoodParent (rootedCodes8 256) := by decide +kernel
theorem rootedMoveValid8_256 : (rootedMoves8 256).Valid (rootedCodes8 256) 0 := by decide +kernel
theorem rootedHashPoint8_256 : rootedHash (rootedCodes8 256) = 140422501 := by decide +kernel

theorem rootedGoodPoint8_257 : GoodParent (rootedCodes8 257) := by decide +kernel
theorem rootedMoveValid8_257 : (rootedMoves8 257).Valid (rootedCodes8 257) 0 := by decide +kernel
theorem rootedHashPoint8_257 : rootedHash (rootedCodes8 257) = 4377978739045 := by decide +kernel

theorem rootedGoodPoint8_258 : GoodParent (rootedCodes8 258) := by decide +kernel
theorem rootedMoveValid8_258 : (rootedMoves8 258).Valid (rootedCodes8 258) 0 := by decide +kernel
theorem rootedHashPoint8_258 : rootedHash (rootedCodes8 258) = 146458405 := by decide +kernel

theorem rootedGoodPoint8_259 : GoodParent (rootedCodes8 259) := by decide +kernel
theorem rootedMoveValid8_259 : (rootedMoves8 259).Valid (rootedCodes8 259) 0 := by decide +kernel
theorem rootedHashPoint8_259 : rootedHash (rootedCodes8 259) = 2998438565 := by decide +kernel

end ExactPath.TipGap.Finite
