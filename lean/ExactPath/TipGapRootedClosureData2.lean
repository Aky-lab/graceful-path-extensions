import ExactPath.TipGapRootedData2
import ExactPath.TipGapRootedData3

namespace ExactPath.TipGap.Finite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def rootedClosure2 : Fin 2 → Fin 3 → Fin 4 × IsoCertificate 3 :=
  ![![⟨0,⟨![0,1,2,3],![0,1,2]⟩⟩,⟨1,⟨![0,2,1,3],![1,0,2]⟩⟩,⟨1,⟨![0,1,2,3],![0,1,2]⟩⟩],![⟨1,⟨![0,2,3,1],![1,2,0]⟩⟩,⟨2,⟨![0,1,2,3],![0,1,2]⟩⟩,⟨3,⟨![0,1,2,3],![0,1,2]⟩⟩]]

end ExactPath.TipGap.Finite
