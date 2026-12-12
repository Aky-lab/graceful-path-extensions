import ExactPath.GeneralPacketCompoundLift
import ExactPath.GeneralPacketCompoundAlpha
import ExactPath.GeneralPacketRootedReindex

namespace ExactPath.QuotientPacket

universe u v

/-- General named compound lift. The rooted orientation and old exit vertices
are literal graph data; physical depth and bounded recursion ranks are derived. -/
theorem compound_lift {I : Type u} {Q : SimpleGraph I} {h : ℕ}
    (g : GracefulLabeling Q h) {root : I} (E : RootedEdgeEncoding Q root)
    (V : I → Type v) (G : ∀ i,SimpleGraph (V i)) (m : I → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (t : I → ℕ) (hp : ∀ i,0<2*t i)
    (exitPort : ∀ i,i≠root → V (E.parent i))
    (A D c : ℕ) (hseed : ∀ i,m i+1≤c)
    (htlo : ∀ i,A≤t i) (hthi : ∀ i,t i+c≤A+D)
    (hlarge : 8*((h+1)*((2*(h+1)+1)*D+c)+c)+16≤A) :
    Graceful (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi)))) := by
  let d := depth g
  let EH := reindexedEncoding d E
  obtain ⟨F,hF,hrank⟩ := exists_bounded_encoding EH
  simp only [Fintype.card_fin] at hrank
  have hparent (j : Fin (h+1)) : d.symm (F.parent j)=E.parent (d.symm j) := by
    rw [congrFun hF j]
    exact d.symm_apply_apply _
  let exits := reindexedExit d E F hparent V exitPort
  let gH := g.pullback (quotientIso Q d)
  have hd : ∀ i,depth gH i=i := reindexed_depth Q g
  have hh := compound_lift_indexed gH hd F hrank
    (fun j => V (d.symm j)) (fun j => G (d.symm j)) (fun j => m (d.symm j))
    (fun j => seed (d.symm j)) (fun j => connected (d.symm j))
    (fun j => r (d.symm j)) (fun j => t (d.symm j)) (fun j => hp (d.symm j))
    exits A D c (fun j => hseed (d.symm j)) (fun j => htlo (d.symm j))
    (fun j => hthi (d.symm j)) hlarge
  let U (i : I) := V i ⊕ Fin (2*t i)
  let Gin (i : I) := pendantGraph (G i) (r i) (2*t i)
  let ent (i : I) (_hi : i≠root) : U i := pendantTip (2*t i) (hp i)
  let out (i : I) (hi : i≠root) : U (E.parent i) := .inl (exitPort i hi)
  have hiso := rootedReindexedGraphIso d E F hparent U Gin ent out
  apply (graceful_iso_iff hiso).mp
  have he : reindexedExit d E F hparent U out=
      (fun j hj => Sum.inl (exits j hj)) := by
    funext j hj
    exact reindexedExit_map d E F hparent V exitPort (fun _ => Sum.inl) j hj
  rw [he]
  exact hh

/-- The same named actual compound graph is alpha for a balanced-alpha quotient. -/
theorem compound_alpha_lift {I : Type u} {Q : SimpleGraph I} {h : ℕ}
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1) {root : I} (E : RootedEdgeEncoding Q root)
    (V : I → Type v) (G : ∀ i,SimpleGraph (V i)) (m : I → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (connected : ∀ i,(G i).Connected)
    (r : ∀ i,V i) (t : I → ℕ) (hp : ∀ i,0<2*t i)
    (exitPort : ∀ i,i≠root → V (E.parent i))
    (A D c : ℕ) (hseed : ∀ i,m i+1≤c)
    (htlo : ∀ i,A≤t i) (hthi : ∀ i,t i+c≤A+D)
    (hlarge : 8*((h+1)*((2*(h+1)+1)*D+c)+c)+16≤A) :
    Alpha (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi)))) := by
  let d := depth g.toGracefulLabeling
  let EH := reindexedEncoding d E
  obtain ⟨F,hF,hrank⟩ := exists_bounded_encoding EH
  simp only [Fintype.card_fin] at hrank
  have hparent (j : Fin (h+1)) : d.symm (F.parent j)=E.parent (d.symm j) := by
    rw [congrFun hF j]
    exact d.symm_apply_apply _
  let exits := reindexedExit d E F hparent V exitPort
  let gH := g.pullback (quotientIso Q d)
  have hd : ∀ i,depth gH.toGracefulLabeling i=i := reindexed_depth Q g.toGracefulLabeling
  have hh := compound_alpha_lift_indexed gH hmid hd F hrank
    (fun j => V (d.symm j)) (fun j => G (d.symm j)) (fun j => m (d.symm j))
    (fun j => seed (d.symm j)) (fun j => connected (d.symm j))
    (fun j => r (d.symm j)) (fun j => t (d.symm j)) (fun j => hp (d.symm j))
    exits A D c (fun j => hseed (d.symm j)) (fun j => htlo (d.symm j))
    (fun j => hthi (d.symm j)) hlarge
  let U (i : I) := V i ⊕ Fin (2*t i)
  let Gin (i : I) := pendantGraph (G i) (r i) (2*t i)
  let ent (i : I) (_hi : i≠root) : U i := pendantTip (2*t i) (hp i)
  let out (i : I) (hi : i≠root) : U (E.parent i) := .inl (exitPort i hi)
  have hiso := rootedReindexedGraphIso d E F hparent U Gin ent out
  apply (alpha_iso_iff hiso).mp
  have he : reindexedExit d E F hparent U out=
      (fun j hj => Sum.inl (exits j hj)) := by
    funext j hj
    exact reindexedExit_map d E F hparent V exitPort (fun _ => Sum.inl) j hj
  rw [he]
  exact hh

/-- Literal compound replacement is a tree whenever its quotient and seeds are
 trees, independently of the quantitative labeling construction. -/
theorem compound_packet_isTree {I : Type u} {Q : SimpleGraph I} {h : ℕ}
    (g : GracefulLabeling Q h) (hQ : Q.IsTree) {root : I} (E : RootedEdgeEncoding Q root)
    (V : I → Type v) (G : ∀ i,SimpleGraph (V i)) (m : I → ℕ)
    (seed : ∀ i,AlphaLabeling (G i) (m i)) (trees : ∀ i,(G i).IsTree)
    (r : ∀ i,V i) (t : I → ℕ) (hp : ∀ i,0<2*t i)
    (exitPort : ∀ i,i≠root → V (E.parent i)) :
    (graph Q (fun i => V i ⊕ Fin (2*t i))
      (fun i => pendantGraph (G i) (r i) (2*t i))
      (rootedPorts E (fun i => V i ⊕ Fin (2*t i))
        (fun i _ => pendantTip (2*t i) (hp i))
        (fun i hi => Sum.inl (exitPort i hi)))).IsTree := by
  letI : Fintype I := Fintype.ofEquiv _ g.label.symm
  letI : ∀ i,Finite (V i) := fun i => Finite.of_equiv _ (seed i).label.symm
  exact isTree _ _ _ _ hQ (fun i => pendantGraph_isTree _ _ _ (trees i))

end ExactPath.QuotientPacket
