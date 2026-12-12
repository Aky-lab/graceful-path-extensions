import ExactPath.GeneralPacketSparseCompoundWitness
import ExactPath.QuotientAlphaMidpoint

namespace ExactPath.QuotientPacket
open scoped BigOperators
universe u

 theorem sparse_compound_lift_depth {h M : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : GracefulLabeling Q h) (hdepth : ∀ i,depth g i=i)
    {root : Fin (h+1)} (E : RootedEdgeEncoding Q root)
    (V : Fin (h+1) → Type u) (G : ∀ i,SimpleGraph (V i)) (m : Fin (h+1) → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (exitPort : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    {name : Fin (h+1) → Fin M} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin M → ℕ} {d : Fin M → ℤ} (R : CorrectedComparableBaseline name H p S d)
    (hpbit : ∀ i,p i≤1) (hparity : ∀ i,(m i+1)%2=p i%2)
    (C : ℕ) (hseed : ∀ i,m i+1≤C) (hdegree : ∀ v,Q.degree v≤2*M)
    (hlarge : 100*((h+1)+1)^2*(C+1)+200*(M+1)^2*(∑j,(d j).natAbs)≤H/(h+1)) :
    ∃ (t : Fin (h+1) → ℕ) (hp : ∀ i,0<2*t i),
      (∀ i,m i+2*t i+1=R.lower i+R.upper i) ∧
    Graceful (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi)))) := by
  obtain ⟨t,hpos,hsize,a,b,f,hsum,hports,hsame⟩ := sparse_compound_corrected_witness
    g hdepth E V G m seed connected r exitPort R hpbit hparity C hseed hdegree hlarge
  exact ⟨t,hpos,hsize,_,⟨indexedGracefulPacking g _ _ f _ hports⟩⟩

 theorem sparse_compound_alpha_lift_depth {h M : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1) (hdepth : ∀ i,depth g.toGracefulLabeling i=i)
    {root : Fin (h+1)} (E : RootedEdgeEncoding Q root)
    (V : Fin (h+1) → Type u) (G : ∀ i,SimpleGraph (V i)) (m : Fin (h+1) → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (exitPort : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    {name : Fin (h+1) → Fin M} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin M → ℕ} {d : Fin M → ℤ} (R : CorrectedComparableBaseline name H p S d)
    (hpbit : ∀ i,p i≤1) (hparity : ∀ i,(m i+1)%2=p i%2)
    (C : ℕ) (hseed : ∀ i,m i+1≤C) (hdegree : ∀ v,Q.degree v≤2*M)
    (hlarge : 100*((h+1)+1)^2*(C+1)+200*(M+1)^2*(∑j,(d j).natAbs)≤H/(h+1)) :
    ∃ (t : Fin (h+1) → ℕ) (hp : ∀ i,0<2*t i),
      (∀ i,m i+2*t i+1=R.lower i+R.upper i) ∧
    Alpha (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi)))) := by
  obtain ⟨t,hpos,hsize,a,b,f,hsum,hports,hsame⟩ := sparse_compound_corrected_witness
    g.toGracefulLabeling hdepth E V G m seed connected r exitPort R hpbit hparity C hseed hdegree hlarge
  exact ⟨t,hpos,hsize,_,⟨balancedIndexedAlphaPacking g _ _ f hmid hdepth _ hports hsame⟩⟩

end ExactPath.QuotientPacket
