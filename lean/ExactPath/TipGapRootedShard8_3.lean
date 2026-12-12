import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_30 : GoodParent (rootedCodes8 30) := by decide +kernel
theorem rootedMoveValid8_30 : (rootedMoves8 30).Valid (rootedCodes8 30) 0 := by decide +kernel
theorem rootedHashPoint8_30 : rootedHash (rootedCodes8 30) = 2114125 := by decide +kernel

theorem rootedGoodPoint8_31 : GoodParent (rootedCodes8 31) := by decide +kernel
theorem rootedMoveValid8_31 : (rootedMoves8 31).Valid (rootedCodes8 31) 0 := by decide +kernel
theorem rootedHashPoint8_31 : rootedHash (rootedCodes8 31) = 6093 := by decide +kernel

theorem rootedGoodPoint8_32 : GoodParent (rootedCodes8 32) := by decide +kernel
theorem rootedMoveValid8_32 : (rootedMoves8 32).Valid (rootedCodes8 32) 0 := by decide +kernel
theorem rootedHashPoint8_32 : rootedHash (rootedCodes8 32) = 40813 := by decide +kernel

theorem rootedGoodPoint8_33 : GoodParent (rootedCodes8 33) := by decide +kernel
theorem rootedMoveValid8_33 : (rootedMoves8 33).Valid (rootedCodes8 33) 0 := by decide +kernel
theorem rootedHashPoint8_33 : rootedHash (rootedCodes8 33) = 3132909 := by decide +kernel

theorem rootedGoodPoint8_34 : GoodParent (rootedCodes8 34) := by decide +kernel
theorem rootedMoveValid8_34 : (rootedMoves8 34).Valid (rootedCodes8 34) 0 := by decide +kernel
theorem rootedHashPoint8_34 : rootedHash (rootedCodes8 34) = 108368109 := by decide +kernel

theorem rootedGoodPoint8_35 : GoodParent (rootedCodes8 35) := by decide +kernel
theorem rootedMoveValid8_35 : (rootedMoves8 35).Valid (rootedCodes8 35) 0 := by decide +kernel
theorem rootedHashPoint8_35 : rootedHash (rootedCodes8 35) = 4371954810093 := by decide +kernel

theorem rootedGoodPoint8_36 : GoodParent (rootedCodes8 36) := by decide +kernel
theorem rootedMoveValid8_36 : (rootedMoves8 36).Valid (rootedCodes8 36) 0 := by decide +kernel
theorem rootedHashPoint8_36 : rootedHash (rootedCodes8 36) = 2897 := by decide +kernel

theorem rootedGoodPoint8_37 : GoodParent (rootedCodes8 37) := by decide +kernel
theorem rootedMoveValid8_37 : (rootedMoves8 37).Valid (rootedCodes8 37) 0 := by decide +kernel
theorem rootedHashPoint8_37 : rootedHash (rootedCodes8 37) = 19053 := by decide +kernel

theorem rootedGoodPoint8_38 : GoodParent (rootedCodes8 38) := by decide +kernel
theorem rootedMoveValid8_38 : (rootedMoves8 38).Valid (rootedCodes8 38) 0 := by decide +kernel
theorem rootedHashPoint8_38 : rootedHash (rootedCodes8 38) = 2196333 := by decide +kernel

theorem rootedGoodPoint8_39 : GoodParent (rootedCodes8 39) := by decide +kernel
theorem rootedMoveValid8_39 : (rootedMoves8 39).Valid (rootedCodes8 39) 0 := by decide +kernel
theorem rootedHashPoint8_39 : rootedHash (rootedCodes8 39) = 106285 := by decide +kernel

end ExactPath.TipGap.Finite
