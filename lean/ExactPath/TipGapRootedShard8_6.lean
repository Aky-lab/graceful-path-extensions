import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_60 : GoodParent (rootedCodes8 60) := by decide +kernel
theorem rootedMoveValid8_60 : (rootedMoves8 60).Valid (rootedCodes8 60) 0 := by decide +kernel
theorem rootedHashPoint8_60 : rootedHash (rootedCodes8 60) = 1869 := by decide +kernel

theorem rootedGoodPoint8_61 : GoodParent (rootedCodes8 61) := by decide +kernel
theorem rootedMoveValid8_61 : (rootedMoves8 61).Valid (rootedCodes8 61) 0 := by decide +kernel
theorem rootedHashPoint8_61 : rootedHash (rootedCodes8 61) = 10509 := by decide +kernel

theorem rootedGoodPoint8_62 : GoodParent (rootedCodes8 62) := by decide +kernel
theorem rootedMoveValid8_62 : (rootedMoves8 62).Valid (rootedCodes8 62) 0 := by decide +kernel
theorem rootedHashPoint8_62 : rootedHash (rootedCodes8 62) = 2091021 := by decide +kernel

theorem rootedGoodPoint8_63 : GoodParent (rootedCodes8 63) := by decide +kernel
theorem rootedMoveValid8_63 : (rootedMoves8 63).Valid (rootedCodes8 63) 0 := by decide +kernel
theorem rootedHashPoint8_63 : rootedHash (rootedCodes8 63) = 1645 := by decide +kernel

theorem rootedGoodPoint8_64 : GoodParent (rootedCodes8 64) := by decide +kernel
theorem rootedMoveValid8_64 : (rootedMoves8 64).Valid (rootedCodes8 64) 0 := by decide +kernel
theorem rootedHashPoint8_64 : rootedHash (rootedCodes8 64) = 681 := by decide +kernel

theorem rootedGoodPoint8_65 : GoodParent (rootedCodes8 65) := by decide +kernel
theorem rootedMoveValid8_65 : (rootedMoves8 65).Valid (rootedCodes8 65) 0 := by decide +kernel
theorem rootedHashPoint8_65 : rootedHash (rootedCodes8 65) = 2921 := by decide +kernel

theorem rootedGoodPoint8_66 : GoodParent (rootedCodes8 66) := by decide +kernel
theorem rootedMoveValid8_66 : (rootedMoves8 66).Valid (rootedCodes8 66) 0 := by decide +kernel
theorem rootedHashPoint8_66 : rootedHash (rootedCodes8 66) = 13001 := by decide +kernel

theorem rootedGoodPoint8_67 : GoodParent (rootedCodes8 67) := by decide +kernel
theorem rootedMoveValid8_67 : (rootedMoves8 67).Valid (rootedCodes8 67) 0 := by decide +kernel
theorem rootedHashPoint8_67 : rootedHash (rootedCodes8 67) = 2125769 := by decide +kernel

theorem rootedGoodPoint8_68 : GoodParent (rootedCodes8 68) := by decide +kernel
theorem rootedMoveValid8_68 : (rootedMoves8 68).Valid (rootedCodes8 68) 0 := by decide +kernel
theorem rootedHashPoint8_68 : rootedHash (rootedCodes8 68) = 6729 := by decide +kernel

theorem rootedGoodPoint8_69 : GoodParent (rootedCodes8 69) := by decide +kernel
theorem rootedMoveValid8_69 : (rootedMoves8 69).Valid (rootedCodes8 69) 0 := by decide +kernel
theorem rootedHashPoint8_69 : rootedHash (rootedCodes8 69) = 42441 := by decide +kernel

end ExactPath.TipGap.Finite
