import ExactPath.TipGapRootedData1
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def rootedHashValues1 : List ℕ := [5]

theorem rootedHashValuesExact1 :
    List.ofFn (fun i => rootedHash (rootedCodes1 i)) = rootedHashValues1 := by decide +kernel

theorem rootedHashValuesNodup1 : rootedHashValues1.Nodup := by decide +kernel

theorem rootedHashInjective1 : Function.Injective (fun i => rootedHash (rootedCodes1 i)) := by
  apply List.nodup_ofFn.mp
  rw [rootedHashValuesExact1]
  exact rootedHashValuesNodup1

end ExactPath.TipGap.Finite
