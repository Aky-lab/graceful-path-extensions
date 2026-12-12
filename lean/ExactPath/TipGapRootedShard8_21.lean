import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_210 : GoodParent (rootedCodes8 210) := by decide +kernel
theorem rootedMoveValid8_210 : (rootedMoves8 210).Valid (rootedCodes8 210) 0 := by decide +kernel
theorem rootedHashPoint8_210 : rootedHash (rootedCodes8 210) = 365338978906606237729724549067136487215829693930725 := by decide +kernel

theorem rootedGoodPoint8_211 : GoodParent (rootedCodes8 211) := by decide +kernel
theorem rootedMoveValid8_211 : (rootedMoves8 211).Valid (rootedCodes8 211) 0 := by decide +kernel
theorem rootedHashPoint8_211 : rootedHash (rootedCodes8 211) = 6921 := by decide +kernel

theorem rootedGoodPoint8_212 : GoodParent (rootedCodes8 212) := by decide +kernel
theorem rootedMoveValid8_212 : (rootedMoves8 212).Valid (rootedCodes8 212) 0 := by decide +kernel
theorem rootedHashPoint8_212 : rootedHash (rootedCodes8 212) = 40649 := by decide +kernel

theorem rootedGoodPoint8_213 : GoodParent (rootedCodes8 213) := by decide +kernel
theorem rootedMoveValid8_213 : (rootedMoves8 213).Valid (rootedCodes8 213) 0 := by decide +kernel
theorem rootedHashPoint8_213 : rootedHash (rootedCodes8 213) = 3120201 := by decide +kernel

theorem rootedGoodPoint8_214 : GoodParent (rootedCodes8 214) := by decide +kernel
theorem rootedMoveValid8_214 : (rootedMoves8 214).Valid (rootedCodes8 214) 0 := by decide +kernel
theorem rootedHashPoint8_214 : rootedHash (rootedCodes8 214) = 108286281 := by decide +kernel

theorem rootedGoodPoint8_215 : GoodParent (rootedCodes8 215) := by decide +kernel
theorem rootedMoveValid8_215 : (rootedMoves8 215).Valid (rootedCodes8 215) 0 := by decide +kernel
theorem rootedHashPoint8_215 : rootedHash (rootedCodes8 215) = 4371938084169 := by decide +kernel

theorem rootedGoodPoint8_216 : GoodParent (rootedCodes8 216) := by decide +kernel
theorem rootedMoveValid8_216 : (rootedMoves8 216).Valid (rootedCodes8 216) 0 := by decide +kernel
theorem rootedHashPoint8_216 : rootedHash (rootedCodes8 216) = 30277 := by decide +kernel

theorem rootedGoodPoint8_217 : GoodParent (rootedCodes8 217) := by decide +kernel
theorem rootedMoveValid8_217 : (rootedMoves8 217).Valid (rootedCodes8 217) 0 := by decide +kernel
theorem rootedHashPoint8_217 : rootedHash (rootedCodes8 217) = 2304325 := by decide +kernel

theorem rootedGoodPoint8_218 : GoodParent (rootedCodes8 218) := by decide +kernel
theorem rootedMoveValid8_218 : (rootedMoves8 218).Valid (rootedCodes8 218) 0 := by decide +kernel
theorem rootedHashPoint8_218 : rootedHash (rootedCodes8 218) = 131045 := by decide +kernel

theorem rootedGoodPoint8_219 : GoodParent (rootedCodes8 219) := by decide +kernel
theorem rootedMoveValid8_219 : (rootedMoves8 219).Valid (rootedCodes8 219) 0 := by decide +kernel
theorem rootedHashPoint8_219 : rootedHash (rootedCodes8 219) = 4639717 := by decide +kernel

end ExactPath.TipGap.Finite
