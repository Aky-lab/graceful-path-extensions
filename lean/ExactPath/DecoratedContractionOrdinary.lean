import ExactPath.DecoratedContractionImages
import ExactPath.DecoratedContractionSegments

namespace ExactPath.DecoratedContraction
attribute [local instance] Classical.propDecidable
open PacketContraction
universe v
variable {I : Type} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)
    (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)

 theorem ordinary_component_range (e : {i : I // i≠root}) (i : Fin (k e))
    (hfirst : ¬(e=central ∧ i.val=0)) (hlast : i.val+1≠k e)
    (start : ℕ) (hstart : start+(if e=central then 1 else 0)=packetPrefix (w e) i)
    (hb : start+w e i≤length e) :
    Set.range (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩)=
    Set.range (segmentEmbedding E V G parentPort childPort length e start (w e i) hb) := by
  classical
  ext z
  cases z with
  | inl z =>
    rcases z with ⟨j,v⟩
    apply iff_of_false ?_ (segment_range_old E V G parentPort childPort length e start (w e i) hb j v)
    by_cases hj : j=root
    · subst j
      rw [component_range_root]
      exact hfirst
    · rw [component_range_child (f := ⟨j,hj⟩)]
      exact fun h => hlast h.2
  | inr z =>
    rcases z with ⟨f,j⟩
    rw [component_range_internal,segment_range_internal_all]
    by_cases hf : f=e
    · subst f
      simp only [eq_self_iff_true,true_and]
      omega
    · simp [hf,Ne.symm hf]

/-- An unmarked packet is its literal consecutive connector path. -/
noncomputable def ordinaryComponentIso (e : {i : I // i≠root}) (i : Fin (k e))
    (hfirst : ¬(e=central ∧ i.val=0)) (hlast : i.val+1≠k e)
    (start : ℕ) (hstart : start+(if e=central then 1 else 0)=packetPrefix (w e) i)
    (hb : start+w e i≤length e) :
    packetPieceGraph E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ ≃g
      SimpleGraph.pathGraph (w e i) :=
  equalRangeIso (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩)
    (segmentEmbedding E V G parentPort childPort length e start (w e i) hb)
    (ordinary_component_range E length positive central hc k w hw hsum V G parentPort childPort e i hfirst hlast start hstart hb)

end ExactPath.DecoratedContraction
