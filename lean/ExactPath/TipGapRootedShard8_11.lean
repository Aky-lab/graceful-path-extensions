import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_110 : GoodParent (rootedCodes8 110) := by decide +kernel
theorem rootedMoveValid8_110 : (rootedMoves8 110).Valid (rootedCodes8 110) 0 := by decide +kernel
theorem rootedHashPoint8_110 : rootedHash (rootedCodes8 110) = 900509232012201 := by decide +kernel

theorem rootedGoodPoint8_111 : GoodParent (rootedCodes8 111) := by decide +kernel
theorem rootedMoveValid8_111 : (rootedMoves8 111).Valid (rootedCodes8 111) 0 := by decide +kernel
theorem rootedHashPoint8_111 : rootedHash (rootedCodes8 111) = 2362708498608551849 := by decide +kernel

theorem rootedGoodPoint8_112 : GoodParent (rootedCodes8 112) := by decide +kernel
theorem rootedMoveValid8_112 : (rootedMoves8 112).Valid (rootedCodes8 112) 0 := by decide +kernel
theorem rootedHashPoint8_112 : rootedHash (rootedCodes8 112) = 94607748674237306899304361 := by decide +kernel

theorem rootedGoodPoint8_113 : GoodParent (rootedCodes8 113) := by decide +kernel
theorem rootedMoveValid8_113 : (rootedMoves8 113).Valid (rootedCodes8 113) 0 := by decide +kernel
theorem rootedHashPoint8_113 : rootedHash (rootedCodes8 113) = 137489839366499000222771813572521 := by decide +kernel

theorem rootedGoodPoint8_114 : GoodParent (rootedCodes8 114) := by decide +kernel
theorem rootedMoveValid8_114 : (rootedMoves8 114).Valid (rootedCodes8 114) 0 := by decide +kernel
theorem rootedHashPoint8_114 : rootedHash (rootedCodes8 114) = 365338978906606237729724396156395693696687137202089 := by decide +kernel

theorem rootedGoodPoint8_115 : GoodParent (rootedCodes8 115) := by decide +kernel
theorem rootedMoveValid8_115 : (rootedMoves8 115).Valid (rootedCodes8 115) 0 := by decide +kernel
theorem rootedHashPoint8_115 : rootedHash (rootedCodes8 115) = 145 := by decide +kernel

theorem rootedGoodPoint8_116 : GoodParent (rootedCodes8 116) := by decide +kernel
theorem rootedMoveValid8_116 : (rootedMoves8 116).Valid (rootedCodes8 116) 0 := by decide +kernel
theorem rootedHashPoint8_116 : rootedHash (rootedCodes8 116) = 269 := by decide +kernel

theorem rootedGoodPoint8_117 : GoodParent (rootedCodes8 117) := by decide +kernel
theorem rootedMoveValid8_117 : (rootedMoves8 117).Valid (rootedCodes8 117) 0 := by decide +kernel
theorem rootedHashPoint8_117 : rootedHash (rootedCodes8 117) = 1837 := by decide +kernel

theorem rootedGoodPoint8_118 : GoodParent (rootedCodes8 118) := by decide +kernel
theorem rootedMoveValid8_118 : (rootedMoves8 118).Valid (rootedCodes8 118) 0 := by decide +kernel
theorem rootedHashPoint8_118 : rootedHash (rootedCodes8 118) = 10477 := by decide +kernel

theorem rootedGoodPoint8_119 : GoodParent (rootedCodes8 119) := by decide +kernel
theorem rootedMoveValid8_119 : (rootedMoves8 119).Valid (rootedCodes8 119) 0 := by decide +kernel
theorem rootedHashPoint8_119 : rootedHash (rootedCodes8 119) = 2090989 := by decide +kernel

end ExactPath.TipGap.Finite
