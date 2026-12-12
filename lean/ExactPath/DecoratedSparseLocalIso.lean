import ExactPath.DecoratedSparseWidths
import ExactPath.DecoratedContractionMixed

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

/-- Every computed component is an actual even-tail compound, including the
ordinary pieces whose seeds have one or two vertices. -/
noncomputable def localCompoundIso (p : Piece k) :
    packetPieceGraph E length positive central hc k w hw hsum V G parentPort childPort p ≃g
      pendantGraph (pieceSeed E central k V G m a conn parentPort childPort bit p).graph
        (pieceSeed E central k V G m a conn parentPort childPort bit p).mark (2*t p) := by
  rcases p with ⟨e,i⟩
  by_cases hl : i.val+1=k e
  · have ht : w e i-1=2*t ⟨e,i⟩ := by
      rw [hwidth,physicalWidth_child E central k hk V G m a conn parentPort childPort bit t e i hl]
      omega
    have he : pieceSeed E central k V G m a conn parentPort childPort bit ⟨e,i⟩=originalSeed V G m a conn e.val (childPort e) := by
      simp only [pieceSeed,hl,ite_true]
    apply seedIsoCast _ _ _ he.symm
    exact (childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hl
      (terminal_tail_bound E length central k w hw hsum hk e i)).trans
      (pendantRewidthIso (G e.val) (childPort e) _ _ ht)
  · by_cases hf : e=central ∧ i.val=0
    · have he := hf.1
      have hi := hf.2
      subst e
      have ht : w central i-1=2*t ⟨central,i⟩ := by
        rw [hwidth,physicalWidth_root E central hc k hk V G m a conn parentPort childPort bit t i hi]
        omega
      have he : pieceSeed E central k V G m a conn parentPort childPort bit ⟨central,i⟩=originalSeed V G m a conn (E.parent central.val) (parentPort central) := by
        simp only [pieceSeed,hl,ite_false]
        simp only [hi,eq_self_iff_true,and_self,ite_true]
      apply seedIsoCast _ _ _ he.symm
      exact (parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi
        (terminal_tail_bound E length central k w hw hsum hk central i)).trans
        (pendantRewidthIso (G (E.parent central.val)) (parentPort central) _ _ ht)
    · have ht : 2*t ⟨e,i⟩+smallOrder (bit ⟨e,i⟩)=w e i := by
        rw [hwidth,physicalWidth_ordinary E central k V G m a conn parentPort childPort bit t e i hl hf]
      let start := packetPrefix (w e) i-(if e=central then 1 else 0)
      have hs : start+(if e=central then 1 else 0)=packetPrefix (w e) i := by
        have hh := ordinary_prefix_lower central k w hw e i hf
        dsimp only [start]
        apply Nat.sub_add_cancel
        by_cases he : e=central <;> simpa only [he,ite_true,ite_false] using hh
      have hs' : start+(if e=central then 1 else 0)=packetPrefix (w e) i := hs
      have he : pieceSeed E central k V G m a conn parentPort childPort bit ⟨e,i⟩=smallSeed (bit ⟨e,i⟩) := by
        simp only [pieceSeed,hl,ite_false,hf]
      apply seedIsoCast _ _ _ he.symm
      exact (ordinaryComponentIso E length positive central hc k w hw hsum V G parentPort childPort e i hf hl start (by by_cases he : e=central <;> simpa only [he,ite_true,ite_false] using hs)
        (by
          have hb := ordinary_interval_bound E length central k w hw hsum e i hf hl
          dsimp only [start]
          by_cases he : e=central <;> simpa only [he,ite_true,ite_false] using hb)).trans
        (pathCompoundWidthIso _ _ _ (smallOrder_pos _) ht).symm

end ExactPath.DecoratedSparse
