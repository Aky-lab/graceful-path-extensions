import ExactPath.DecoratedSparseLocalIso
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


 theorem localCompoundIso_entry (p : Piece k)
    (hp : ¬(p.1=central ∧ p.2.val=0)) (ht : 0<2*t p)
    (x : Fin (w p.1 p.2)) (hx : x.val=0)
    (v : packetFiber E length positive central hc k w hw hsum V ⟨p,x⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum p ⟨x,v⟩=
      pendantTip (2*t p) ht := by
  rcases p with ⟨e,i⟩
  by_cases hl : i.val+1=k e
  · have hwi : w e i=2*t ⟨e,i⟩+1 := (hwidth e i).trans
      (physicalWidth_child E central k hk V G m a conn parentPort childPort bit t e i hl)
    simp only [localCompoundIso,hl,dif_pos,RelIso.trans_apply]
    apply seedIsoCast_tip
    change pendantRewidthIso (G e.val) (childPort e) (w e i-1) (2*t ⟨e,i⟩) _
      (childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hl _ ⟨x,v⟩)=_
    rw [childComponentIso_entry E length positive central hc k hk w hw hsum V G parentPort childPort e i hl
      (terminal_tail_bound E length central k w hw hsum hk e i) (by omega) x hx v]
    exact pendantRewidthIso_tip _ _ _ _ _ _ _
  · simp only [localCompoundIso,hl,dif_neg,hp,RelIso.trans_apply]
    simp only [dite_false]
    apply seedIsoCast_tip
    change (pathCompoundWidthIso (smallOrder (bit ⟨e,i⟩)) (2*t ⟨e,i⟩) (w e i) _ _).symm
      (ordinaryComponentIso E length positive central hc k w hw hsum V G parentPort childPort e i hp hl
        (packetPrefix (w e) i-(if e=central then 1 else 0))
        (by
          have hh := ordinary_prefix_lower central k w hw e i hp
          by_cases he : e=central <;> simp only [he,ite_true,ite_false] at hh ⊢ <;> omega)
        (by
          have hh := ordinary_interval_bound E length central k w hw hsum e i hp hl
          by_cases he : e=central <;> simpa only [he,ite_true,ite_false] using hh) ⟨x,v⟩)=_
    rw [ordinaryComponentIso_coordinate]
    exact pathCompoundWidthIso_tip _ _ _ _ ht _ x hx

end ExactPath.DecoratedSparse
