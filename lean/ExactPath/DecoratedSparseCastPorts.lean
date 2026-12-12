import ExactPath.DecoratedSparseSeeds
import ExactPath.GeneralPacketCompoundState

namespace ExactPath.DecoratedSparse

 theorem compoundVertex_cast_old {I : Type} (S : I → SeedData) (t : I → ℕ)
    (hp : ∀i,0<2*t i) {i j : I} (h : i=j) (v : (S j).Vertex) :
    QuotientPacket.compoundVertex (S i).mark (t i) (hp i)
      (Eq.mp (congrArg (fun i => Unit ⊕ (S i).Vertex) h.symm) (.inr v))=
      .inl (Eq.mp (congrArg (fun i => (S i).Vertex) h.symm) v) := by
  subst j
  rfl

end ExactPath.DecoratedSparse
