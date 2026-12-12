import ExactPath.DecoratedSparseEntry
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



 theorem localCompoundIso_ordinaryExit (p : Piece k)
    (hl : p.2.val+1≠k p.1) (hf : ¬(p.1=central ∧ p.2.val=0))
    (x : Fin (w p.1 p.2)) (hx : x.val+1=w p.1 p.2)
    (v : packetFiber E length positive central hc k w hw hsum V ⟨p,x⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum p ⟨x,v⟩=
      .inl (ordinarySeedLast E central k V G m a conn parentPort childPort bit p hl hf) := by
  rcases p with ⟨e,i⟩
  simp only [localCompoundIso,hl,hf,dite_false,ordinarySeedLast]
  apply seedIsoCast_old
  change (pathCompoundWidthIso (smallOrder (bit ⟨e,i⟩)) (2*t ⟨e,i⟩) (w e i) _ _).symm
      (ordinaryComponentIso E length positive central hc k w hw hsum V G parentPort childPort e i hf hl
        (packetPrefix (w e) i-(if e=central then 1 else 0))
        (by
          have hh := ordinary_prefix_lower central k w hw e i hf
          by_cases he : e=central <;> simp only [he,ite_true,ite_false] at hh ⊢ <;> omega)
        (by
          have hh := ordinary_interval_bound E length central k w hw hsum e i hf hl
          by_cases he : e=central <;> simpa only [he,ite_true,ite_false] using hh) ⟨x,v⟩)=_
  rw [ordinaryComponentIso_coordinate]
  exact pathCompoundWidthIso_exit _ _ _ _ _ x hx

 theorem localCompoundIso_rootExit (i : Fin (k central)) (hi : i.val=0)
    (ht : 0<2*t ⟨central,i⟩) (x : Fin (w central i)) (hx : x.val+1=w central i)
    (v : packetFiber E length positive central hc k w hw hsum V ⟨⟨central,i⟩,x⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum ⟨central,i⟩ ⟨x,v⟩=
      pendantTip (2*t ⟨central,i⟩) ht := by
  have hl : i.val+1≠k central := by have := hk central; omega
  have hf : central=central ∧ i.val=0 := ⟨rfl,hi⟩
  have hwi : w central i=2*t ⟨central,i⟩+1 := (hwidth central i).trans
    (physicalWidth_root E central hc k hk V G m a conn parentPort childPort bit t i hi)
  have hn1 : ¬1=k central := by have := hk central; omega
  simp only [localCompoundIso,hl,hf,dite_false,dite_true]
  simp only [Nat.zero_add,hn1,dite_false,true_and,dite_true]
  apply seedIsoCast_tip
  change pendantRewidthIso (G (E.parent central.val)) (parentPort central) (w central i-1) (2*t ⟨central,i⟩) _
    (parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi _ ⟨x,v⟩)=_
  rw [parentComponentIso_tip E length positive central hc k hk w hw hsum V G parentPort childPort i hi
    (terminal_tail_bound E length central k w hw hsum hk central i) (by omega) x hx v]
  exact pendantRewidthIso_tip _ _ _ _ _ _ _

end ExactPath.DecoratedSparse
