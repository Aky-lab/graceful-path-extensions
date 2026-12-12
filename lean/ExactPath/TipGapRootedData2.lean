import ExactPath.TipGapFiniteMoveCertificate
import ExactPath.TipGapFiniteIsoCertificate

namespace ExactPath.TipGap.Finite
def rootedCodes2 : Fin 2 → ParentCode 2 :=
  ![![0,0],![0,1]]

def rootedMoves2 : Fin 2 → MoveCertificate 2 :=
  ![⟨![0,1,2],true,1,1⟩,⟨![1,0,2],true,1,2⟩]

def rootedSequential2 : Fin 2 → MoveCertificate 2 :=
  ![⟨![0,1,2],true,1,1⟩,⟨![1,0,2],true,1,2⟩]

end ExactPath.TipGap.Finite
