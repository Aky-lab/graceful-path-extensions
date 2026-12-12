import ExactPath.TipGapFiniteMoveCertificate
import ExactPath.TipGapFiniteIsoCertificate

namespace ExactPath.TipGap.Finite
def rootedCodes4 : Fin 9 → ParentCode 4 :=
  ![![0,0,0,0],![0,0,0,3],![0,0,2,2],![0,0,2,3],![0,1,0,3],![0,1,1,1],![0,1,1,3],![0,1,2,2],![0,1,2,3]]

def rootedMoves4 : Fin 9 → MoveCertificate 4 :=
  ![⟨![0,1,2,3,4],true,1,1⟩,⟨![0,1,3,4,2],true,5,0⟩,⟨![4,2,0,1,3],true,0,3⟩,⟨![0,4,3,1,2],false,2,3⟩,⟨![3,0,4,1,2],false,3,2⟩,⟨![1,0,2,3,4],true,1,2⟩,⟨![3,0,1,4,2],false,1,2⟩,⟨![1,2,0,3,4],true,2,2⟩,⟨![2,1,3,0,4],true,2,3⟩]

def rootedSequential4 : Fin 9 → MoveCertificate 4 :=
  ![⟨![0,1,2,3,4],true,1,1⟩,⟨![0,1,3,4,2],true,5,0⟩,⟨![4,2,0,1,3],true,0,3⟩,⟨![0,4,3,1,2],true,4,3⟩,⟨![4,0,3,2,1],true,0,6⟩,⟨![1,0,2,3,4],true,1,2⟩,⟨![4,0,3,2,1],true,0,2⟩,⟨![1,2,0,3,4],true,2,2⟩,⟨![2,1,3,0,4],true,2,3⟩]

end ExactPath.TipGap.Finite
