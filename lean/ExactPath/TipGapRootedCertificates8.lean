import ExactPath.TipGapRootedAssembly8

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem rootedGood8 : ∀ i, GoodParent (rootedCodes8 i) := rootedGoodAll8
theorem rootedMovesValid8 : ∀ i, (rootedMoves8 i).Valid (rootedCodes8 i) 0 := rootedMoveAll8

end ExactPath.TipGap.Finite
