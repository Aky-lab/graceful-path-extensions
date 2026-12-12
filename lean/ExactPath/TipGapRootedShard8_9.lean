import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_90 : GoodParent (rootedCodes8 90) := by decide +kernel
theorem rootedMoveValid8_90 : (rootedMoves8 90).Valid (rootedCodes8 90) 0 := by decide +kernel
theorem rootedHashPoint8_90 : rootedHash (rootedCodes8 90) = 109035369 := by decide +kernel

theorem rootedGoodPoint8_91 : GoodParent (rootedCodes8 91) := by decide +kernel
theorem rootedMoveValid8_91 : (rootedMoves8 91).Valid (rootedCodes8 91) 0 := by decide +kernel
theorem rootedHashPoint8_91 : rootedHash (rootedCodes8 91) = 4372088630121 := by decide +kernel

theorem rootedGoodPoint8_92 : GoodParent (rootedCodes8 92) := by decide +kernel
theorem rootedMoveValid8_92 : (rootedMoves8 92).Valid (rootedCodes8 92) 0 := by decide +kernel
theorem rootedHashPoint8_92 : rootedHash (rootedCodes8 92) = 40809 := by decide +kernel

theorem rootedGoodPoint8_93 : GoodParent (rootedCodes8 93) := by decide +kernel
theorem rootedMoveValid8_93 : (rootedMoves8 93).Valid (rootedCodes8 93) 0 := by decide +kernel
theorem rootedHashPoint8_93 : rootedHash (rootedCodes8 93) = 2390121 := by decide +kernel

theorem rootedGoodPoint8_94 : GoodParent (rootedCodes8 94) := by decide +kernel
theorem rootedMoveValid8_94 : (rootedMoves8 94).Valid (rootedCodes8 94) 0 := by decide +kernel
theorem rootedHashPoint8_94 : rootedHash (rootedCodes8 94) = 236201 := by decide +kernel

theorem rootedGoodPoint8_95 : GoodParent (rootedCodes8 95) := by decide +kernel
theorem rootedMoveValid8_95 : (rootedMoves8 95).Valid (rootedCodes8 95) 0 := by decide +kernel
theorem rootedHashPoint8_95 : rootedHash (rootedCodes8 95) = 6260009 := by decide +kernel

theorem rootedGoodPoint8_96 : GoodParent (rootedCodes8 96) := by decide +kernel
theorem rootedMoveValid8_96 : (rootedMoves8 96).Valid (rootedCodes8 96) 0 := by decide +kernel
theorem rootedHashPoint8_96 : rootedHash (rootedCodes8 96) = 146458409 := by decide +kernel

theorem rootedGoodPoint8_97 : GoodParent (rootedCodes8 97) := by decide +kernel
theorem rootedMoveValid8_97 : (rootedMoves8 97).Valid (rootedCodes8 97) 0 := by decide +kernel
theorem rootedHashPoint8_97 : rootedHash (rootedCodes8 97) = 4469494917929 := by decide +kernel

theorem rootedGoodPoint8_98 : GoodParent (rootedCodes8 98) := by decide +kernel
theorem rootedMoveValid8_98 : (rootedMoves8 98).Valid (rootedCodes8 98) 0 := by decide +kernel
theorem rootedHashPoint8_98 : rootedHash (rootedCodes8 98) = 37039401 := by decide +kernel

theorem rootedGoodPoint8_99 : GoodParent (rootedCodes8 99) := by decide +kernel
theorem rootedMoveValid8_99 : (rootedMoves8 99).Valid (rootedCodes8 99) 0 := by decide +kernel
theorem rootedHashPoint8_99 : rootedHash (rootedCodes8 99) = 1665129641 := by decide +kernel

end ExactPath.TipGap.Finite
