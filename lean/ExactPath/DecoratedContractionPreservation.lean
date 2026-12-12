import ExactPath.DecoratedContractionEndPieces
import ExactPath.DecoratedContractionOrdinary

namespace ExactPath.DecoratedContraction
attribute [local instance] Classical.propDecidable
open PacketContraction
universe v
variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)
    (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)

 theorem parentComponentIso_source (i : Fin (k central)) (hi : i.val=0)
    (hb : w central i-1≤length central) (x) :
    parentEndEmbedding E V G parentPort childPort length central (w central i-1) hb
      (parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi hb x)=
      componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨central,i⟩ x :=
  equalRangeIso_commutes _ _ _ x

 theorem childComponentIso_source (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val+1=k e)
    (hb : w e i-1≤length e) (x) :
    childEndEmbedding E V G parentPort childPort length e (w e i-1) hb
      (childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hi hb x)=
      componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ x :=
  equalRangeIso_commutes _ _ _ x

 theorem ordinaryComponentIso_source (e : {i : I // i≠root}) (i : Fin (k e))
    (hfirst : ¬(e=central ∧ i.val=0)) (hlast : i.val+1≠k e)
    (start : ℕ) (hstart : start+(if e=central then 1 else 0)=packetPrefix (w e) i)
    (hb : start+w e i≤length e) (x) :
    segmentEmbedding E V G parentPort childPort length e start (w e i) hb
      (ordinaryComponentIso E length positive central hc k w hw hsum V G parentPort childPort e i hfirst hlast start hstart hb x)=
      componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ x :=
  equalRangeIso_commutes _ _ _ x

end ExactPath.DecoratedContraction
