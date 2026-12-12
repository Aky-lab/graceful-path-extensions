import ExactPath.GeneralPacketSparseCompoundAlpha

namespace ExactPath.QuotientPacket
open scoped BigOperators
universe u v

 theorem sparse_compound_lift_real {I : Type u} [Fintype I] {h M : ℕ} {Q : SimpleGraph I} [DecidableRel Q.Adj]
    (g : GracefulLabeling Q h)
    {root : I} (E : RootedEdgeEncoding Q root)
    (V : I → Type v) (G : ∀ i,SimpleGraph (V i)) (m : I → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (exitPort : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    {name : Fin (h+1) → Fin M} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin M → ℕ} {d : Fin M → ℤ} (R : CorrectedComparableBaseline name H p S d)
    (hpbit : ∀ i,p i≤1) (hparity : ∀ i,(m i+1)%2=p (depth g i)%2)
    (C : ℕ) (hseed : ∀ i,m i+1≤C) (hdegree : ∀ v,Q.degree v≤2*M)
    (hlarge : 100*(((h+1:ℕ):ℝ)+1)^2*((C:ℝ)+1)+200*((M:ℝ)+1)^2*(∑j,|(d j:ℝ)|)≤(H/(h+1):ℕ)) :
    ∃ (t : I → ℕ) (hp : ∀ i,0<2*t i),
      (∀ i,m i+2*t i+1=R.lower (depth g i)+R.upper (depth g i)) ∧
    (∀ i,t i=(R.lower (depth g i)+R.upper (depth g i)-(m i+1))/2) ∧
    Graceful (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi)))) := by
  have hnat := sparse_compound_reserve_of_real (q:=h+1) C (H/(h+1)) d hlarge
  obtain ⟨t,hp,hsize,hg⟩ := sparse_compound_lift g E V G m seed connected r exitPort R
    hpbit hparity C hseed hdegree hnat
  refine ⟨t,hp,hsize,?_,hg⟩
  intro i
  have := hsize i
  omega

 theorem sparse_compound_alpha_lift_real {I : Type u} [Fintype I] {h M : ℕ} {Q : SimpleGraph I} [DecidableRel Q.Adj]
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1)
    {root : I} (E : RootedEdgeEncoding Q root)
    (V : I → Type v) (G : ∀ i,SimpleGraph (V i)) (m : I → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (exitPort : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    {name : Fin (h+1) → Fin M} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin M → ℕ} {d : Fin M → ℤ} (R : CorrectedComparableBaseline name H p S d)
    (hpbit : ∀ i,p i≤1) (hparity : ∀ i,(m i+1)%2=p (depth g.toGracefulLabeling i)%2)
    (C : ℕ) (hseed : ∀ i,m i+1≤C) (hdegree : ∀ v,Q.degree v≤2*M)
    (hlarge : 100*(((h+1:ℕ):ℝ)+1)^2*((C:ℝ)+1)+200*((M:ℝ)+1)^2*(∑j,|(d j:ℝ)|)≤(H/(h+1):ℕ)) :
    ∃ (t : I → ℕ) (hp : ∀ i,0<2*t i),
      (∀ i,m i+2*t i+1=R.lower (depth g.toGracefulLabeling i)+R.upper (depth g.toGracefulLabeling i)) ∧
    (∀ i,t i=(R.lower (depth g.toGracefulLabeling i)+R.upper (depth g.toGracefulLabeling i)-(m i+1))/2) ∧
    Alpha (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi)))) := by
  have hnat := sparse_compound_reserve_of_real (q:=h+1) C (H/(h+1)) d hlarge
  obtain ⟨t,hp,hsize,hg⟩ := sparse_compound_alpha_lift g hmid E V G m seed connected r exitPort R
    hpbit hparity C hseed hdegree hnat
  refine ⟨t,hp,hsize,?_,hg⟩
  intro i
  have := hsize i
  omega

/-- The operational construction retains the actual tree, including tip exits. -/
 theorem sparse_compound_packet_isTree {I : Type u} [Fintype I] {Q : SimpleGraph I}
    (hQ : Q.IsTree) {root : I} (E : RootedEdgeEncoding Q root)
    (V : I → Type v) (G : ∀ i,SimpleGraph (V i)) (m : I → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (trees : ∀ i,(G i).IsTree)
    (r : ∀ i,V i) (t : I → ℕ) (hp : ∀ i,0<2*t i)
    (exits : ∀ i,i≠root → CompoundPort (V (E.parent i))) :
    (graph Q (fun i => V i ⊕ Fin (2*t i)) (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E _ (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exits i hi)))).IsTree := by
  letI : ∀ i,Finite (V i) := fun i => Finite.of_equiv _ (seed i).label.symm
  exact isTree _ _ _ _ hQ (fun i => pendantGraph_isTree _ _ _ (trees i))

end ExactPath.QuotientPacket
