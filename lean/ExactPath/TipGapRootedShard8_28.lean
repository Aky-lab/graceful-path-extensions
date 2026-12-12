import ExactPath.TipGapRootedData8
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedGoodPoint8_280 : GoodParent (rootedCodes8 280) := by decide +kernel
theorem rootedMoveValid8_280 : (rootedMoves8 280).Valid (rootedCodes8 280) 0 := by decide +kernel
theorem rootedHashPoint8_280 : rootedHash (rootedCodes8 280) = 381848721404769489118951671229213909216941369921445 := by decide +kernel

theorem rootedGoodPoint8_281 : GoodParent (rootedCodes8 281) := by decide +kernel
theorem rootedMoveValid8_281 : (rootedMoves8 281).Valid (rootedCodes8 281) 0 := by decide +kernel
theorem rootedHashPoint8_281 : rootedHash (rootedCodes8 281) = 810916876939198647224020791205 := by decide +kernel

theorem rootedGoodPoint8_282 : GoodParent (rootedCodes8 282) := by decide +kernel
theorem rootedMoveValid8_282 : (rootedMoves8 282).Valid (rootedCodes8 282) 0 := by decide +kernel
theorem rootedHashPoint8_282 : rootedHash (rootedCodes8 282) = 5582391449397077240405909965270007717 := by decide +kernel

theorem rootedGoodPoint8_283 : GoodParent (rootedCodes8 283) := by decide +kernel
theorem rootedMoveValid8_283 : (rootedMoves8 283).Valid (rootedCodes8 283) 0 := by decide +kernel
theorem rootedHashPoint8_283 : rootedHash (rootedCodes8 283) = 8950626109207650901252042168758300032707424317792165 := by decide +kernel

theorem rootedGoodPoint8_284 : GoodParent (rootedCodes8 284) := by decide +kernel
theorem rootedMoveValid8_284 : (rootedMoves8 284).Valid (rootedCodes8 284) 0 := by decide +kernel
theorem rootedHashPoint8_284 : rootedHash (rootedCodes8 284) = 18903455929025698202901238727938323143859829886388714998044860325 := by decide +kernel

theorem rootedGoodPoint8_285 : GoodParent (rootedCodes8 285) := by decide +kernel
theorem rootedMoveValid8_285 : (rootedMoves8 285).Valid (rootedCodes8 285) 0 := by decide +kernel
theorem rootedHashPoint8_285 : rootedHash (rootedCodes8 285) = 133472569508521677503139972517335009022889462418844369330479463819154657319297609174034202576402751397 := by decide +kernel

end ExactPath.TipGap.Finite
