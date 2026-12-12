import ExactPath.TipGapRootedData1
import ExactPath.TipGapRootedData2

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def rootedClosure1 : Fin 1 → Fin 2 → Fin 2 × IsoCertificate 2 :=
  ![![⟨0,⟨![0,1,2],![0,1]⟩⟩,⟨1,⟨![0,1,2],![0,1]⟩⟩]]

end ExactPath.TipGap.Finite
