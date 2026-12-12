import ExactPath.DecoratedContractionRegroup
import ExactPath.QuotientPacketPortMap

namespace ExactPath.DecoratedContraction
open QuotientPacket
universe u v w
variable {I : Type u} (Q : SimpleGraph I) (V : I → Type v) (W : I → Type w)
    (G : ∀i,SimpleGraph (V i)) (H : ∀i,SimpleGraph (W i)) (p : Ports Q V)

def componentMap (f : ∀i,G i →g H i) :
    QuotientPacket.graph Q V G p →g QuotientPacket.graph Q W H (p.map fun i => f i) where
  toFun := sigmaMap fun i => f i
  map_rel' := by
    intro x y h
    rcases packet_adj_cases Q V G p h with ⟨i,v,z,rfl,rfl,hvz⟩ | ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · exact (QuotientPacket.inclusion Q W H _ i).map_rel ((f i).map_rel hvz)
    · exact QuotientPacket.bridge Q W H _ e
    · exact (QuotientPacket.bridge Q W H _ e).symm

/-- Component isomorphisms transport all actual bridge endpoints literally. -/
def componentIso (f : ∀i,G i ≃g H i) :
    QuotientPacket.graph Q V G p ≃g QuotientPacket.graph Q W H (p.map fun i => f i) where
  toEquiv := Equiv.sigmaCongrRight fun i => (f i).toEquiv
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    constructor
    · intro h
      have hh := (componentMap Q W V H G (p.map fun i => f i) (fun i => (f i).symm.toHom)).map_rel h
      have hp : (p.map (fun i => f i)).map (fun i => (f i).symm)=p := by
        apply ports_ext
        · funext e
          rcases he : p.left e with ⟨a,v⟩
          change sigmaMap (fun i => (f i).symm) (sigmaMap (fun i => f i) (p.left e))=⟨a,v⟩
          rw [he]
          exact congrArg (Sigma.mk a) ((f a).toEquiv.symm_apply_apply v)
        · funext e
          rcases he : p.right e with ⟨a,v⟩
          change sigmaMap (fun i => (f i).symm) (sigmaMap (fun i => f i) (p.right e))=⟨a,v⟩
          rw [he]
          exact congrArg (Sigma.mk a) ((f a).toEquiv.symm_apply_apply v)
      change (QuotientPacket.graph Q V G _).Adj ⟨i,(f i).symm (f i x)⟩ ⟨j,(f j).symm (f j y)⟩ at hh
      change (QuotientPacket.graph Q V G ((p.map (fun i => f i)).map (fun i => (f i).symm))).Adj
        ⟨i,(f i).toEquiv.symm ((f i).toEquiv x)⟩ ⟨j,(f j).toEquiv.symm ((f j).toEquiv y)⟩ at hh
      rw [hp,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hh
      exact hh
    · exact (componentMap Q V W G H p (fun i => (f i).toHom)).map_rel

end ExactPath.DecoratedContraction
