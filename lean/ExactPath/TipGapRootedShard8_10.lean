import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_100 : GoodParent (rootedCodes8 100) := by decide +kernel
theorem rootedMoveValid8_100 : (rootedMoves8 100).Valid (rootedCodes8 100) 0 := by decide +kernel
theorem rootedHashPoint8_100 : rootedHash (rootedCodes8 100) = 9815074941609 := by decide +kernel

theorem rootedGoodPoint8_101 : GoodParent (rootedCodes8 101) := by decide +kernel
theorem rootedMoveValid8_101 : (rootedMoves8 101).Valid (rootedCodes8 101) 0 := by decide +kernel
theorem rootedHashPoint8_101 : rootedHash (rootedCodes8 101) = 11743645531082409 := by decide +kernel

theorem rootedGoodPoint8_102 : GoodParent (rootedCodes8 102) := by decide +kernel
theorem rootedMoveValid8_102 : (rootedMoves8 102).Valid (rootedCodes8 102) 0 := by decide +kernel
theorem rootedHashPoint8_102 : rootedHash (rootedCodes8 102) = 19113988861434112327327401 := by decide +kernel

theorem rootedGoodPoint8_103 : GoodParent (rootedCodes8 103) := by decide +kernel
theorem rootedMoveValid8_103 : (rootedMoves8 103).Valid (rootedCodes8 103) 0 := by decide +kernel
theorem rootedHashPoint8_103 : rootedHash (rootedCodes8 103) = 8352105 := by decide +kernel

theorem rootedGoodPoint8_104 : GoodParent (rootedCodes8 104) := by decide +kernel
theorem rootedMoveValid8_104 : (rootedMoves8 104).Valid (rootedCodes8 104) 0 := by decide +kernel
theorem rootedHashPoint8_104 : rootedHash (rootedCodes8 104) = 362750121 := by decide +kernel

theorem rootedGoodPoint8_105 : GoodParent (rootedCodes8 105) := by decide +kernel
theorem rootedMoveValid8_105 : (rootedMoves8 105).Valid (rootedCodes8 105) 0 := by decide +kernel
theorem rootedHashPoint8_105 : rootedHash (rootedCodes8 105) = 4823847898281 := by decide +kernel

theorem rootedGoodPoint8_106 : GoodParent (rootedCodes8 106) := by decide +kernel
theorem rootedMoveValid8_106 : (rootedMoves8 106).Valid (rootedCodes8 106) 0 := by decide +kernel
theorem rootedHashPoint8_106 : rootedHash (rootedCodes8 106) = 11295013289 := by decide +kernel

theorem rootedGoodPoint8_107 : GoodParent (rootedCodes8 107) := by decide +kernel
theorem rootedMoveValid8_107 : (rootedMoves8 107).Valid (rootedCodes8 107) 0 := by decide +kernel
theorem rootedHashPoint8_107 : rootedHash (rootedCodes8 107) = 20123532077481 := by decide +kernel

theorem rootedGoodPoint8_108 : GoodParent (rootedCodes8 108) := by decide +kernel
theorem rootedMoveValid8_108 : (rootedMoves8 108).Valid (rootedCodes8 108) 0 := by decide +kernel
theorem rootedHashPoint8_108 : rootedHash (rootedCodes8 108) = 15949832433681321 := by decide +kernel

theorem rootedGoodPoint8_109 : GoodParent (rootedCodes8 109) := by decide +kernel
theorem rootedMoveValid8_109 : (rootedMoves8 109).Valid (rootedCodes8 109) 0 := by decide +kernel
theorem rootedHashPoint8_109 : rootedHash (rootedCodes8 109) = 19540949859327961775920041 := by decide +kernel

end ExactPath.TipGap.Finite
