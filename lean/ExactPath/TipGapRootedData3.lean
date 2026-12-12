import ExactPath.TipGapFiniteMoveCertificate
import ExactPath.TipGapFiniteIsoCertificate

namespace ExactPath.TipGap.Finite
def rootedCodes3 : Fin 4 → ParentCode 3 :=
  ![![0,0,0],![0,0,2],![0,1,1],![0,1,2]]

def rootedMoves3 : Fin 4 → MoveCertificate 3 :=
  ![⟨![0,1,2,3],true,1,1⟩,⟨![0,3,2,1],false,2,3⟩,⟨![1,0,2,3],true,1,2⟩,⟨![1,2,0,3],true,2,2⟩]

def rootedSequential3 : Fin 4 → MoveCertificate 3 :=
  ![⟨![0,1,2,3],true,1,1⟩,⟨![0,3,2,1],true,4,0⟩,⟨![1,0,2,3],true,1,2⟩,⟨![1,2,0,3],true,2,2⟩]

end ExactPath.TipGap.Finite
