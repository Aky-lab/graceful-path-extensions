import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_220 : GoodParent (rootedCodes8 220) := by decide +kernel
theorem rootedMoveValid8_220 : (rootedMoves8 220).Valid (rootedCodes8 220) 0 := by decide +kernel
theorem rootedHashPoint8_220 : rootedHash (rootedCodes8 220) = 127103077 := by decide +kernel

theorem rootedGoodPoint8_221 : GoodParent (rootedCodes8 221) := by decide +kernel
theorem rootedMoveValid8_221 : (rootedMoves8 221).Valid (rootedCodes8 221) 0 := by decide +kernel
theorem rootedHashPoint8_221 : rootedHash (rootedCodes8 221) = 4420666041445 := by decide +kernel

theorem rootedGoodPoint8_222 : GoodParent (rootedCodes8 222) := by decide +kernel
theorem rootedMoveValid8_222 : (rootedMoves8 222).Valid (rootedCodes8 222) 0 := by decide +kernel
theorem rootedHashPoint8_222 : rootedHash (rootedCodes8 222) = 30404197 := by decide +kernel

theorem rootedGoodPoint8_223 : GoodParent (rootedCodes8 223) := by decide +kernel
theorem rootedMoveValid8_223 : (rootedMoves8 223).Valid (rootedCodes8 223) 0 := by decide +kernel
theorem rootedHashPoint8_223 : rootedHash (rootedCodes8 223) = 1539934565 := by decide +kernel

theorem rootedGoodPoint8_224 : GoodParent (rootedCodes8 224) := by decide +kernel
theorem rootedMoveValid8_224 : (rootedMoves8 224).Valid (rootedCodes8 224) 0 := by decide +kernel
theorem rootedHashPoint8_224 : rootedHash (rootedCodes8 224) = 9726876014437 := by decide +kernel

theorem rootedGoodPoint8_225 : GoodParent (rootedCodes8 225) := by decide +kernel
theorem rootedMoveValid8_225 : (rootedMoves8 225).Valid (rootedCodes8 225) 0 := by decide +kernel
theorem rootedHashPoint8_225 : rootedHash (rootedCodes8 225) = 11725613937195877 := by decide +kernel

theorem rootedGoodPoint8_226 : GoodParent (rootedCodes8 226) := by decide +kernel
theorem rootedMoveValid8_226 : (rootedMoves8 226).Valid (rootedCodes8 226) 0 := by decide +kernel
theorem rootedHashPoint8_226 : rootedHash (rootedCodes8 226) = 19113842599504672361548645 := by decide +kernel

theorem rootedGoodPoint8_227 : GoodParent (rootedCodes8 227) := by decide +kernel
theorem rootedMoveValid8_227 : (rootedMoves8 227).Valid (rootedCodes8 227) 0 := by decide +kernel
theorem rootedHashPoint8_227 : rootedHash (rootedCodes8 227) = 20809 := by decide +kernel

theorem rootedGoodPoint8_228 : GoodParent (rootedCodes8 228) := by decide +kernel
theorem rootedMoveValid8_228 : (rootedMoves8 228).Valid (rootedCodes8 228) 0 := by decide +kernel
theorem rootedHashPoint8_228 : rootedHash (rootedCodes8 228) = 2101321 := by decide +kernel

theorem rootedGoodPoint8_229 : GoodParent (rootedCodes8 229) := by decide +kernel
theorem rootedMoveValid8_229 : (rootedMoves8 229).Valid (rootedCodes8 229) 0 := by decide +kernel
theorem rootedHashPoint8_229 : rootedHash (rootedCodes8 229) = 88805 := by decide +kernel

end ExactPath.TipGap.Finite
