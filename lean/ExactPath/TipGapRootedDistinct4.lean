import ExactPath.TipGapRootedData4
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def rootedHashValues4 : List ℕ := [17,45,105,1449,73,197,1765,10405,2090917]

theorem rootedHashValuesExact4 :
    List.ofFn (fun i => rootedHash (rootedCodes4 i)) = rootedHashValues4 := by decide +kernel

theorem rootedHashValuesNodup4 : rootedHashValues4.Nodup := by decide +kernel

theorem rootedHashInjective4 : Function.Injective (fun i => rootedHash (rootedCodes4 i)) := by
  apply List.nodup_ofFn.mp
  rw [rootedHashValuesExact4]
  exact rootedHashValuesNodup4

end ExactPath.TipGap.Finite
