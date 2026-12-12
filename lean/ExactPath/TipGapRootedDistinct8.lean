import ExactPath.TipGapRootedAssembly8
import ExactPath.TipGapRootedHashDistinct8

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem rootedHashValuesExact8 :
    List.ofFn (fun i => rootedHash (rootedCodes8 i)) = rootedHashValues8 := by
  have hf : (fun i => rootedHash (rootedCodes8 i))=rootedHashValueFn8 := funext rootedHashAll8
  rw [hf]
  change List.ofFn rootedHashValues8.get=rootedHashValues8
  exact List.ofFn_get _

theorem rootedHashValuesNodup8 : rootedHashValues8.Nodup := rootedHashValuesDistinct8

theorem rootedHashInjective8 : Function.Injective (fun i => rootedHash (rootedCodes8 i)) := by
  apply List.nodup_ofFn.mp
  rw [rootedHashValuesExact8]
  exact rootedHashValuesNodup8

end ExactPath.TipGap.Finite
