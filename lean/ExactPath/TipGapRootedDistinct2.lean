import ExactPath.TipGapRootedData2
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def rootedHashValues2 : List ℕ := [9,37]

theorem rootedHashValuesExact2 :
    List.ofFn (fun i => rootedHash (rootedCodes2 i)) = rootedHashValues2 := by decide +kernel

theorem rootedHashValuesNodup2 : rootedHashValues2.Nodup := by decide +kernel

theorem rootedHashInjective2 : Function.Injective (fun i => rootedHash (rootedCodes2 i)) := by
  apply List.nodup_ofFn.mp
  rw [rootedHashValuesExact2]
  exact rootedHashValuesNodup2

end ExactPath.TipGap.Finite
