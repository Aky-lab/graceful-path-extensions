import ExactPath.TipGapRootedData6
import ExactPath.TipGapRootedInvariant

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def rootedHashValues6 : List ℕ := [25,53,113,1457,81,205,1773,10413,2090925,141,1485,329,2121,11241,2102505,5481,39209,3118761,108284841,4371938082729,109,233,1801,10441,2090953,201,1545,485,2501,12101,2114117,6085,40805,3132901,108368101,4371954810085,2889,19045,2196325,106277,4485925,126292645,4420514660005,30008485,1537110437,9726651462565,11725606140686245,19113842599189892819591077]

theorem rootedHashValuesExact6 :
    List.ofFn (fun i => rootedHash (rootedCodes6 i)) = rootedHashValues6 := by decide +kernel

theorem rootedHashValuesNodup6 : rootedHashValues6.Nodup := by decide +kernel

theorem rootedHashInjective6 : Function.Injective (fun i => rootedHash (rootedCodes6 i)) := by
  apply List.nodup_ofFn.mp
  rw [rootedHashValuesExact6]
  exact rootedHashValuesNodup6

end ExactPath.TipGap.Finite
