import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_80 : GoodParent (rootedCodes8 80) := by decide +kernel
theorem rootedMoveValid8_80 : (rootedMoves8 80).Valid (rootedCodes8 80) 0 := by decide +kernel
theorem rootedHashPoint8_80 : rootedHash (rootedCodes8 80) = 30052329 := by decide +kernel

theorem rootedGoodPoint8_81 : GoodParent (rootedCodes8 81) := by decide +kernel
theorem rootedMoveValid8_81 : (rootedMoves8 81).Valid (rootedCodes8 81) 0 := by decide +kernel
theorem rootedHashPoint8_81 : rootedHash (rootedCodes8 81) = 1537424105 := by decide +kernel

theorem rootedGoodPoint8_82 : GoodParent (rootedCodes8 82) := by decide +kernel
theorem rootedMoveValid8_82 : (rootedMoves8 82).Valid (rootedCodes8 82) 0 := by decide +kernel
theorem rootedHashPoint8_82 : rootedHash (rootedCodes8 82) = 9726676412649 := by decide +kernel

theorem rootedGoodPoint8_83 : GoodParent (rootedCodes8 83) := by decide +kernel
theorem rootedMoveValid8_83 : (rootedMoves8 83).Valid (rootedCodes8 83) 0 := by decide +kernel
theorem rootedHashPoint8_83 : rootedHash (rootedCodes8 83) = 11725607006964969 := by decide +kernel

theorem rootedGoodPoint8_84 : GoodParent (rootedCodes8 84) := by decide +kernel
theorem rootedMoveValid8_84 : (rootedMoves8 84).Valid (rootedCodes8 84) 0 := by decide +kernel
theorem rootedHashPoint8_84 : rootedHash (rootedCodes8 84) = 19113842599224868324252905 := by decide +kernel

theorem rootedGoodPoint8_85 : GoodParent (rootedCodes8 85) := by decide +kernel
theorem rootedMoveValid8_85 : (rootedMoves8 85).Valid (rootedCodes8 85) 0 := by decide +kernel
theorem rootedHashPoint8_85 : rootedHash (rootedCodes8 85) = 11853 := by decide +kernel

theorem rootedGoodPoint8_86 : GoodParent (rootedCodes8 86) := by decide +kernel
theorem rootedMoveValid8_86 : (rootedMoves8 86).Valid (rootedCodes8 86) 0 := by decide +kernel
theorem rootedHashPoint8_86 : rootedHash (rootedCodes8 86) = 2092365 := by decide +kernel

theorem rootedGoodPoint8_87 : GoodParent (rootedCodes8 87) := by decide +kernel
theorem rootedMoveValid8_87 : (rootedMoves8 87).Valid (rootedCodes8 87) 0 := by decide +kernel
theorem rootedHashPoint8_87 : rootedHash (rootedCodes8 87) = 12105 := by decide +kernel

theorem rootedGoodPoint8_88 : GoodParent (rootedCodes8 88) := by decide +kernel
theorem rootedMoveValid8_88 : (rootedMoves8 88).Valid (rootedCodes8 88) 0 := by decide +kernel
theorem rootedHashPoint8_88 : rootedHash (rootedCodes8 88) = 54761 := by decide +kernel

theorem rootedGoodPoint8_89 : GoodParent (rootedCodes8 89) := by decide +kernel
theorem rootedMoveValid8_89 : (rootedMoves8 89).Valid (rootedCodes8 89) 0 := by decide +kernel
theorem rootedHashPoint8_89 : rootedHash (rootedCodes8 89) = 3247209 := by decide +kernel

end ExactPath.TipGap.Finite
