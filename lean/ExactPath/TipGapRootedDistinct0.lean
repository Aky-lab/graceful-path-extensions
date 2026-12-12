import ExactPath.TipGapRootedData0
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def rootedHashValues0 : List ℕ := [1]

theorem rootedHashValuesExact0 :
    List.ofFn (fun i => rootedHash (rootedCodes0 i)) = rootedHashValues0 := by decide +kernel

theorem rootedHashValuesNodup0 : rootedHashValues0.Nodup := by decide +kernel

theorem rootedHashInjective0 : Function.Injective (fun i => rootedHash (rootedCodes0 i)) := by
  apply List.nodup_ofFn.mp
  rw [rootedHashValuesExact0]
  exact rootedHashValuesNodup0

end ExactPath.TipGap.Finite
