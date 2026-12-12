import ExactPath.DecoratedSparseEncoding

namespace ExactPath.DecoratedSparse
open QuotientPacket DecoratedContraction
universe u v w

 theorem inflatedPorts_pair {I : Type u} (Q : SimpleGraph I) (V : I → Type v)
    (G : ∀i,SimpleGraph (V i)) (p : Ports Q V) (W : (Σi,V i) → Type w)
    (port : ∀x y,(QuotientPacket.graph Q V G p).Adj x y → W x)
    (e : Q.edgeSet) (x y : Σi,V i) (hxy : (QuotientPacket.graph Q V G p).Adj x y)
    (he : s(p.left e,p.right e)=s(x,y)) :
    s((inflatedPorts Q V G p W port).left e,(inflatedPorts Q V G p W port).right e)=
      s((⟨x.1,⟨x.2,port x y hxy⟩⟩ : Σi,Σv : V i,W ⟨i,v⟩),⟨y.1,⟨y.2,port y x hxy.symm⟩⟩) := by
  rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · subst x; subst y
    rfl
  · subst x; subst y
    exact Sym2.eq_swap

end ExactPath.DecoratedSparse
