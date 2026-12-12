import ExactPath.GeneralPacketCompoundWitness
import ExactPath.QuotientAlphaMidpoint

namespace ExactPath.QuotientPacket
universe u

theorem compound_alpha_lift_indexed {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1)
    (hdepth : ∀ i,depth g.toGracefulLabeling i=i)
    {root : Fin (h+1)} (E : RootedEdgeEncoding Q root) (hrank : ∀ i,E.rank i<h+1)
    (V : Fin (h+1) → Type u) (G : ∀ i,SimpleGraph (V i)) (m : Fin (h+1) → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (t : Fin (h+1) → ℕ) (hp : ∀ i,0<2*t i)
    (exitPort : ∀ i,i≠root → V (E.parent i))
    (A D c : ℕ) (hseed : ∀ i,m i+1≤c)
    (htlo : ∀ i,A≤t i) (hthi : ∀ i,t i+c≤A+D)
    (hlarge : 8*((h+1)*((2*(h+1)+1)*D+c)+c)+16≤A) :
    Alpha (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi)))) := by
  obtain ⟨a,b,f,_,hports,hbits⟩ := compound_lift_indexed_witness g.toGracefulLabeling hdepth E hrank
    V G m seed connected r t hp exitPort A D c hseed htlo hthi hlarge
  exact ⟨_,⟨balancedIndexedAlphaPacking g _ _ f hmid hdepth _ hports hbits⟩⟩

end ExactPath.QuotientPacket
