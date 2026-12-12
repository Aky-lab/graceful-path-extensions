import ExactPath.DecoratedSparseFixedExits
import ExactPath.DecoratedSparseRewidth
import ExactPath.DecoratedContractionBounds
import ExactPath.DecoratedContractionWidths

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
attribute [local instance] Classical.propDecidable
variable {I : Type} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (V : I → Type) (G : ∀i,SimpleGraph (V i)) (m : I → ℕ)
    (a : ∀i,AlphaLabeling (G i) (m i)) (conn : ∀i,(G i).Connected)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val) (bit : Piece k → Bool)
    (t : Piece k → ℕ)

noncomputable def compoundSize (p : Piece k) :=
  (pieceSeed E central k V G m a conn parentPort childPort bit p).edges+2*t p+1

noncomputable def physicalWidth (e : {i : I // i≠root}) (i : Fin (k e)) :=
  compoundSize E central k V G m a conn parentPort childPort bit t ⟨e,i⟩-
    seedExcess central k (fun i => m i+1) e i

include hk in
 theorem physicalWidth_child (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val+1=k e) :
    physicalWidth E central k V G m a conn parentPort childPort bit t e i=2*t ⟨e,i⟩+1 := by
  have hn : i.val≠0 := by have := hk e; omega
  simp only [physicalWidth,compoundSize,pieceSeed,hi,ite_true,originalSeed,seedExcess,
    hn,and_false,ite_false,Nat.add_sub_cancel,Nat.add_sub_cancel_right,Nat.add_zero]
  omega

include hk hc in
 theorem physicalWidth_root (i : Fin (k central)) (hi : i.val=0) :
    physicalWidth E central k V G m a conn parentPort childPort bit t central i=2*t ⟨central,i⟩+1 := by
  have hn : ¬i.val+1=k central := by have := hk central; omega
  have hn1 : ¬1=k central := by have := hk central; omega
  simp only [physicalWidth,compoundSize,pieceSeed,hn,ite_false,hi,eq_self_iff_true,and_self,
    ite_true,originalSeed,seedExcess,hc,hn1,Nat.add_sub_cancel,Nat.add_sub_cancel_right,Nat.zero_add]
  omega

 theorem physicalWidth_ordinary (e : {i : I // i≠root}) (i : Fin (k e))
    (hl : i.val+1≠k e) (hf : ¬(e=central ∧ i.val=0)) :
    physicalWidth E central k V G m a conn parentPort childPort bit t e i=
      2*t ⟨e,i⟩+smallOrder (bit ⟨e,i⟩) := by
  have hs := smallOrder_pos (bit ⟨e,i⟩)
  simp only [physicalWidth,compoundSize,pieceSeed,hl,ite_false,hf,smallSeed,seedExcess,Nat.sub_zero,Nat.add_zero]
  omega

include hk hc in
 theorem physicalWidth_positive : ∀e i,0<physicalWidth E central k V G m a conn parentPort childPort bit t e i := by
  intro e i
  by_cases hl : i.val+1=k e
  · rw [physicalWidth_child E central k hk V G m a conn parentPort childPort bit t e i hl]
    omega
  · by_cases hf : e=central ∧ i.val=0
    · obtain ⟨he,hi⟩ := hf
      subst e
      rw [physicalWidth_root E central hc k hk V G m a conn parentPort childPort bit t i hi]
      omega
    · rw [physicalWidth_ordinary E central k V G m a conn parentPort childPort bit t e i hl hf]
      have := smallOrder_pos (bit ⟨e,i⟩)
      omega

end ExactPath.DecoratedSparse
