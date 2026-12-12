import ExactPath.TipGapFiniteMoveCertificate
import ExactPath.TipGapFiniteIsoCertificate

namespace ExactPath.TipGap.Finite
def rootedCodes1 : Fin 1 → ParentCode 1 :=
  ![![0]]

def rootedMoves1 : Fin 1 → MoveCertificate 1 :=
  ![⟨![0,1],true,1,1⟩]

def rootedSequential1 : Fin 1 → MoveCertificate 1 :=
  ![⟨![0,1],true,1,1⟩]

end ExactPath.TipGap.Finite
