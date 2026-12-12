import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_70 : GoodParent (rootedCodes8 70) := by decide +kernel
theorem rootedMoveValid8_70 : (rootedMoves8 70).Valid (rootedCodes8 70) 0 := by decide +kernel
theorem rootedHashPoint8_70 : rootedHash (rootedCodes8 70) = 3147081 := by decide +kernel

theorem rootedGoodPoint8_71 : GoodParent (rootedCodes8 71) := by decide +kernel
theorem rootedMoveValid8_71 : (rootedMoves8 71).Valid (rootedCodes8 71) 0 := by decide +kernel
theorem rootedHashPoint8_71 : rootedHash (rootedCodes8 71) = 108451401 := by decide +kernel

theorem rootedGoodPoint8_72 : GoodParent (rootedCodes8 72) := by decide +kernel
theorem rootedMoveValid8_72 : (rootedMoves8 72).Valid (rootedCodes8 72) 0 := by decide +kernel
theorem rootedHashPoint8_72 : rootedHash (rootedCodes8 72) = 4371971537481 := by decide +kernel

theorem rootedGoodPoint8_73 : GoodParent (rootedCodes8 73) := by decide +kernel
theorem rootedMoveValid8_73 : (rootedMoves8 73).Valid (rootedCodes8 73) 0 := by decide +kernel
theorem rootedHashPoint8_73 : rootedHash (rootedCodes8 73) = 3213 := by decide +kernel

theorem rootedGoodPoint8_74 : GoodParent (rootedCodes8 74) := by decide +kernel
theorem rootedMoveValid8_74 : (rootedMoves8 74).Valid (rootedCodes8 74) 0 := by decide +kernel
theorem rootedHashPoint8_74 : rootedHash (rootedCodes8 74) = 20169 := by decide +kernel

theorem rootedGoodPoint8_75 : GoodParent (rootedCodes8 75) := by decide +kernel
theorem rootedMoveValid8_75 : (rootedMoves8 75).Valid (rootedCodes8 75) 0 := by decide +kernel
theorem rootedHashPoint8_75 : rootedHash (rootedCodes8 75) = 2208201 := by decide +kernel

theorem rootedGoodPoint8_76 : GoodParent (rootedCodes8 76) := by decide +kernel
theorem rootedMoveValid8_76 : (rootedMoves8 76).Valid (rootedCodes8 76) 0 := by decide +kernel
theorem rootedHashPoint8_76 : rootedHash (rootedCodes8 76) = 108905 := by decide +kernel

theorem rootedGoodPoint8_77 : GoodParent (rootedCodes8 77) := by decide +kernel
theorem rootedMoveValid8_77 : (rootedMoves8 77).Valid (rootedCodes8 77) 0 := by decide +kernel
theorem rootedHashPoint8_77 : rootedHash (rootedCodes8 77) = 4502889 := by decide +kernel

theorem rootedGoodPoint8_78 : GoodParent (rootedCodes8 78) := by decide +kernel
theorem rootedMoveValid8_78 : (rootedMoves8 78).Valid (rootedCodes8 78) 0 := by decide +kernel
theorem rootedHashPoint8_78 : rootedHash (rootedCodes8 78) = 126382569 := by decide +kernel

theorem rootedGoodPoint8_79 : GoodParent (rootedCodes8 79) := by decide +kernel
theorem rootedMoveValid8_79 : (rootedMoves8 79).Valid (rootedCodes8 79) 0 := by decide +kernel
theorem rootedHashPoint8_79 : rootedHash (rootedCodes8 79) = 4420531480041 := by decide +kernel

end ExactPath.TipGap.Finite
