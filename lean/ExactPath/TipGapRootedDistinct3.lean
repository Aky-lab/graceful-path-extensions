import ExactPath.TipGapRootedData3
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def rootedHashValues3 : List ℕ := [13,41,101,1445]

theorem rootedHashValuesExact3 :
    List.ofFn (fun i => rootedHash (rootedCodes3 i)) = rootedHashValues3 := by decide +kernel

theorem rootedHashValuesNodup3 : rootedHashValues3.Nodup := by decide +kernel

theorem rootedHashInjective3 : Function.Injective (fun i => rootedHash (rootedCodes3 i)) := by
  apply List.nodup_ofFn.mp
  rw [rootedHashValuesExact3]
  exact rootedHashValuesNodup3

end ExactPath.TipGap.Finite
