import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_200 : GoodParent (rootedCodes8 200) := by decide +kernel
theorem rootedMoveValid8_200 : (rootedMoves8 200).Valid (rootedCodes8 200) 0 := by decide +kernel
theorem rootedHashPoint8_200 : rootedHash (rootedCodes8 200) = 362902501 := by decide +kernel

theorem rootedGoodPoint8_201 : GoodParent (rootedCodes8 201) := by decide +kernel
theorem rootedMoveValid8_201 : (rootedMoves8 201).Valid (rootedCodes8 201) 0 := by decide +kernel
theorem rootedHashPoint8_201 : rootedHash (rootedCodes8 201) = 4823865468901 := by decide +kernel

theorem rootedGoodPoint8_202 : GoodParent (rootedCodes8 202) := by decide +kernel
theorem rootedMoveValid8_202 : (rootedMoves8 202).Valid (rootedCodes8 202) 0 := by decide +kernel
theorem rootedHashPoint8_202 : rootedHash (rootedCodes8 202) = 11295863525 := by decide +kernel

theorem rootedGoodPoint8_203 : GoodParent (rootedCodes8 203) := by decide +kernel
theorem rootedMoveValid8_203 : (rootedMoves8 203).Valid (rootedCodes8 203) 0 := by decide +kernel
theorem rootedHashPoint8_203 : rootedHash (rootedCodes8 203) = 20123567964901 := by decide +kernel

theorem rootedGoodPoint8_204 : GoodParent (rootedCodes8 204) := by decide +kernel
theorem rootedMoveValid8_204 : (rootedMoves8 204).Valid (rootedCodes8 204) 0 := by decide +kernel
theorem rootedHashPoint8_204 : rootedHash (rootedCodes8 204) = 15949833444022501 := by decide +kernel

theorem rootedGoodPoint8_205 : GoodParent (rootedCodes8 205) := by decide +kernel
theorem rootedMoveValid8_205 : (rootedMoves8 205).Valid (rootedCodes8 205) 0 := by decide +kernel
theorem rootedHashPoint8_205 : rootedHash (rootedCodes8 205) = 19540949859363325893200101 := by decide +kernel

theorem rootedGoodPoint8_206 : GoodParent (rootedCodes8 206) := by decide +kernel
theorem rootedMoveValid8_206 : (rootedMoves8 206).Valid (rootedCodes8 206) 0 := by decide +kernel
theorem rootedHashPoint8_206 : rootedHash (rootedCodes8 206) = 900509472080101 := by decide +kernel

theorem rootedGoodPoint8_207 : GoodParent (rootedCodes8 207) := by decide +kernel
theorem rootedMoveValid8_207 : (rootedMoves8 207).Valid (rootedCodes8 207) 0 := by decide +kernel
theorem rootedHashPoint8_207 : rootedHash (rootedCodes8 207) = 2362708510905435365 := by decide +kernel

theorem rootedGoodPoint8_208 : GoodParent (rootedCodes8 208) := by decide +kernel
theorem rootedMoveValid8_208 : (rootedMoves8 208).Valid (rootedCodes8 208) 0 := by decide +kernel
theorem rootedHashPoint8_208 : rootedHash (rootedCodes8 208) = 94607748674315120111004901 := by decide +kernel

theorem rootedGoodPoint8_209 : GoodParent (rootedCodes8 209) := by decide +kernel
theorem rootedMoveValid8_209 : (rootedMoves8 209).Valid (rootedCodes8 209) 0 := by decide +kernel
theorem rootedHashPoint8_209 : rootedHash (rootedCodes8 209) = 137489839366499094027620939062501 := by decide +kernel

end ExactPath.TipGap.Finite
