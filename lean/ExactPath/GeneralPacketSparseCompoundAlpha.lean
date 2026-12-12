import ExactPath.GeneralPacketSparseCompoundNamed
import ExactPath.GeneralPacketRootedReindex

namespace ExactPath.QuotientPacket
open scoped BigOperators
universe u v

 theorem sparse_compound_alpha_congr {I : Type u} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (V : I → Type v) (G : ∀ i,SimpleGraph (V i))
    (r : ∀ i,V i) (exits : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    (t s : I → ℕ) (ht : ∀ i,0<2*t i) (hs : ∀ i,0<2*s i) (heq : t=s) :
    Alpha (graph Q (fun i => V i ⊕ Fin (2*t i)) (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E _ (fun i _ => pendantTip (2*t i) (ht i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (ht (E.parent i)) (exits i hi)))) ↔
    Alpha (graph Q (fun i => V i ⊕ Fin (2*s i)) (fun i => pendantGraph (G i) (r i) (2*s i))
      (rootedPorts E _ (fun i _ => pendantTip (2*s i) (hs i))
        (fun i hi => compoundVertex (r (E.parent i)) (s (E.parent i)) (hs (E.parent i)) (exits i hi)))) := by
  subst s
  rfl

 theorem sparse_compound_alpha_lift {I : Type u} [Fintype I] {h M : ℕ} {Q : SimpleGraph I} [DecidableRel Q.Adj]
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1)
    {root : I} (E : RootedEdgeEncoding Q root)
    (V : I → Type v) (G : ∀ i,SimpleGraph (V i)) (m : I → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (exitPort : ∀ i,i≠root → CompoundPort (V (E.parent i)))
    {name : Fin (h+1) → Fin M} {H : ℕ} {p : Fin (h+1) → ℕ}
    {S : Fin M → ℕ} {d : Fin M → ℤ} (R : CorrectedComparableBaseline name H p S d)
    (hpbit : ∀ i,p i≤1) (hparity : ∀ i,(m i+1)%2=p (depth g.toGracefulLabeling i)%2)
    (C : ℕ) (hseed : ∀ i,m i+1≤C) (hdegree : ∀ v,Q.degree v≤2*M)
    (hlarge : 100*((h+1)+1)^2*(C+1)+200*(M+1)^2*(∑j,(d j).natAbs)≤H/(h+1)) :
    ∃ (t : I → ℕ) (hp : ∀ i,0<2*t i),
      (∀ i,m i+2*t i+1=R.lower (depth g.toGracefulLabeling i)+R.upper (depth g.toGracefulLabeling i)) ∧
    Alpha (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi)))) := by
  classical
  let e := depth g.toGracefulLabeling
  let F := reindexedEncoding e E
  have hparent (j : Fin (h+1)) : e.symm (F.parent j)=E.parent (e.symm j) := e.symm_apply_apply _
  let exits := reindexedExit e E F hparent (fun i => CompoundPort (V i)) exitPort
  let gH := g.pullback (quotientIso Q e)
  have hd : ∀ i,depth gH.toGracefulLabeling i=i := reindexed_depth Q g.toGracefulLabeling
  have hdeg : ∀ i,(reindexedQuotient Q e).degree i≤2*M := by
    intro i
    rw [← (quotientIso Q e).degree_eq i]
    simpa only [← SimpleGraph.card_neighborSet_eq_degree,Fintype.card_eq_nat_card] using hdegree (e.symm i)
  obtain ⟨tH,hpH,hsH,hh⟩ := sparse_compound_alpha_lift_depth gH hmid hd F
    (fun j => V (e.symm j)) (fun j => G (e.symm j)) (fun j => m (e.symm j))
    (fun j => seed (e.symm j)) (fun j => connected (e.symm j)) (fun j => r (e.symm j)) exits
    R hpbit (fun j => by simpa only [e,Equiv.apply_symm_apply] using hparity (e.symm j))
    C (fun j => hseed (e.symm j))
    (fun j => by simpa only [← SimpleGraph.card_neighborSet_eq_degree,Fintype.card_eq_nat_card] using hdeg j) hlarge
  let t := fun i => tH (e i)
  have hp : ∀ i,0<2*t i := fun i => hpH (e i)
  have hs : ∀ i,m i+2*t i+1=R.lower (depth g.toGracefulLabeling i)+R.upper (depth g.toGracefulLabeling i) := by
    intro i
    simpa only [Equiv.symm_apply_apply] using hsH (e i)
  refine ⟨t,hp,hs,?_⟩
  let U := fun i => V i ⊕ Fin (2*t i)
  let Gin := fun i => pendantGraph (G i) (r i) (2*t i)
  let ent (i : I) (_hi : i≠root) : U i := pendantTip (2*t i) (hp i)
  let out (i : I) (hi : i≠root) : U (E.parent i) :=
    compoundVertex (r (E.parent i)) (t (E.parent i)) (hp (E.parent i)) (exitPort i hi)
  have hiso := rootedReindexedGraphIso e E F hparent U Gin ent out
  apply (alpha_iso_iff hiso).mp
  have he : reindexedExit e E F hparent U out=
      (fun j hj => compoundVertex (r (e.symm (F.parent j))) (t (e.symm (F.parent j)))
        (hp (e.symm (F.parent j))) (exits j hj)) := by
    funext j hj
    exact reindexedExit_map e E F hparent (fun i => CompoundPort (V i)) exitPort
      (fun i => compoundVertex (r i) (t i) (hp i)) j hj
  rw [he]
  apply (sparse_compound_alpha_congr F (fun j => V (e.symm j)) (fun j => G (e.symm j))
    (fun j => r (e.symm j)) exits (fun j => t (e.symm j)) tH _ hpH
      (by funext j; simp [t])).mpr
  exact hh

end ExactPath.QuotientPacket
