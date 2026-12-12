import ExactPath.DecoratedSparseLocalExits
import ExactPath.DecoratedSparseCoordinates

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
attribute [local instance] Classical.propDecidable
variable {I : Type} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (V : I → Type) (G : ∀i,SimpleGraph (V i)) (m : I → ℕ)
    (a : ∀i,AlphaLabeling (G i) (m i)) (conn : ∀i,(G i).Connected)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val) (bit : Piece k → Bool)
    (t : Piece k → ℕ)
    (w : ∀e,Fin (k e) → ℕ) (hw : ∀e i,0<w e i)
    (hwidth : ∀e i,w e i=physicalWidth E central k V G m a conn parentPort childPort bit t e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)



 theorem localCompoundIso_childOld (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val+1=k e)
    (z : Σx : Fin (w e i),packetFiber E length positive central hc k w hw hsum V ⟨⟨e,i⟩,x⟩)
    (v : V e.val)
    (hz : componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ z=.inl ⟨e.val,v⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum ⟨e,i⟩ z=
      .inl (childSeedVertex E central k V G m a conn parentPort childPort bit e i hi v) := by
  simp only [localCompoundIso,hi,dite_true,childSeedVertex]
  apply seedIsoCast_old
  change pendantRewidthIso (G e.val) (childPort e) (w e i-1) (2*t ⟨e,i⟩) _
    (childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hi _ z)=_
  rw [childComponentIso_of_source E length positive central hc k hk w hw hsum V G parentPort childPort e i hi _ z v hz]
  exact pendantRewidthIso_old _ _ _ _ _ _

 theorem localCompoundIso_rootOld (i : Fin (k central)) (hi : i.val=0)
    (z : Σx : Fin (w central i),packetFiber E length positive central hc k w hw hsum V ⟨⟨central,i⟩,x⟩)
    (v : V (E.parent central.val))
    (hz : componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨central,i⟩ z=.inl ⟨E.parent central.val,v⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum ⟨central,i⟩ z=
      .inl (rootSeedVertex E central k hk V G m a conn parentPort childPort bit i hi v) := by
  have hl : i.val+1≠k central := by have := hk central; omega
  have hf : central=central ∧ i.val=0 := ⟨rfl,hi⟩
  have hn1 : ¬1=k central := by have := hk central; omega
  simp only [localCompoundIso,rootSeedVertex,hl,hf,dite_false,dite_true]
  simp only [Nat.zero_add,hn1,dite_false,true_and,dite_true]
  apply seedIsoCast_old
  change pendantRewidthIso (G (E.parent central.val)) (parentPort central) (w central i-1) (2*t ⟨central,i⟩) _
    (parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi _ z)=_
  rw [parentComponentIso_of_source E length positive central hc k hk w hw hsum V G parentPort childPort i hi _ z v hz]
  exact pendantRewidthIso_old _ _ _ _ _ _

end ExactPath.DecoratedSparse
