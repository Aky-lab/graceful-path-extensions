import ExactPath.TipGapRootedData5
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def rootedHashValues5 : List ℕ := [21,49,109,1453,77,201,1769,10409,2090921,137,1481,325,2117,11237,2102501,5477,39205,3118757,108284837,4371938082725]

theorem rootedHashValuesExact5 :
    List.ofFn (fun i => rootedHash (rootedCodes5 i)) = rootedHashValues5 := by decide +kernel

theorem rootedHashValuesNodup5 : rootedHashValues5.Nodup := by decide +kernel

theorem rootedHashInjective5 : Function.Injective (fun i => rootedHash (rootedCodes5 i)) := by
  apply List.nodup_ofFn.mp
  rw [rootedHashValuesExact5]
  exact rootedHashValuesNodup5

end ExactPath.TipGap.Finite
