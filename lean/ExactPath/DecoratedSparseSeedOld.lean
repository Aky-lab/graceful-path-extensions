import ExactPath.DecoratedSparseOldVertices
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




 theorem localCompoundIso_seedOld (j : I)
    (z : Σx : Fin (w (seedPiece central k hk j).1 (seedPiece central k hk j).2),
      packetFiber E length positive central hc k w hw hsum V ⟨seedPiece central k hk j,x⟩)
    (v : V j)
    (hz : componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort (seedPiece central k hk j) z=.inl ⟨j,v⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum (seedPiece central k hk j) z=
      .inl (seedVertex E central hc k hk V G m a conn parentPort childPort bit j v) := by
  let F := fun p => localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum p
  by_cases hj : j=root
  · subst j
    have he := seedPiece_root central k hk (root:=root)
    simp only [seedVertex,dif_pos rfl]
    simp only [dite_true]
    rw [← dependent_cast_inl (fun p => (pieceSeed E central k V G m a conn parentPort childPort bit p).Vertex) (fun p => 2*t p) he.symm]
    apply dependent_map_eq_cast (fun p => F p) he
    apply localCompoundIso_rootOld
    refine (dependent_apply_cast (fun p => componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort p) he z).trans ?_
    exact hz.trans (congrArg Sum.inl (sigma_cast_eq V hc.symm v))
  · have he := seedPiece_nonroot central k hk ⟨j,hj⟩
    simp only [seedVertex,dif_neg hj]
    rw [← dependent_cast_inl (fun p => (pieceSeed E central k V G m a conn parentPort childPort bit p).Vertex) (fun p => 2*t p) he.symm]
    apply dependent_map_eq_cast (fun p => F p) he
    apply localCompoundIso_childOld
    exact (dependent_apply_cast (fun p => componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort p) he z).trans hz

 theorem localCompoundIso_seedOldAt (p : Piece k) (j : I) (he : p=seedPiece central k hk j)
    (z : Σx : Fin (w p.1 p.2),packetFiber E length positive central hc k w hw hsum V ⟨p,x⟩)
    (v : V j)
    (hz : componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort p z=.inl ⟨j,v⟩) :
    localCompoundIso E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum p z=
      .inl (Eq.mp (congrArg (fun p =>
        (pieceSeed E central k V G m a conn parentPort childPort bit p).Vertex) he.symm)
        (seedVertex E central hc k hk V G m a conn parentPort childPort bit j v)) := by
  subst p
  exact localCompoundIso_seedOld E length positive central hc k hk V G m a conn parentPort childPort bit t w hw hwidth hsum j z v hz

end ExactPath.DecoratedSparse
