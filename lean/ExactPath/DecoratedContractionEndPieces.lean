import ExactPath.DecoratedContractionImages
import ExactPath.DecoratedContractionSegments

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

include hk in
 theorem parent_component_range (i : Fin (k central)) (hi : i.val=0)
    (hb : w central i-1≤length central) :
    Set.range (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨central,i⟩)=
    Set.range (parentEndEmbedding E V G parentPort childPort length central (w central i-1) hb) := by
  classical
  ext z
  cases z with
  | inl z =>
    rcases z with ⟨j,v⟩
    by_cases hj : j=root
    · subst j
      rw [component_range_root,parent_range_old]
      simp [hi,hc]
    · rw [component_range_child (f := ⟨j,hj⟩),parent_range_old]
      have hn : ¬i.val+1=k central := by have := hk central; omega
      simp [hn,hc,hj]
  | inr z =>
    rcases z with ⟨f,j⟩
    rw [component_range_internal,parent_range_internal,packetPrefix_zero (w central) hi]
    by_cases hf : f=central
    · subst f
      simp only [if_pos rfl,eq_self_iff_true,true_and]
      simp only [ite_true]
      have hp := hw central i
      omega
    · simp [hf,Ne.symm hf]

/-- The first central component is exactly the original root seed with its
initial pendant segment. The isomorphism preserves every source vertex ID. -/
noncomputable def parentComponentIso (i : Fin (k central)) (hi : i.val=0)
    (hb : w central i-1≤length central) :
    packetPieceGraph E length positive central hc k w hw hsum V G parentPort childPort ⟨central,i⟩ ≃g
      pendantGraph (G (E.parent central.val)) (parentPort central) (w central i-1) :=
  equalRangeIso (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨central,i⟩)
    (parentEndEmbedding E V G parentPort childPort length central (w central i-1) hb)
    (parent_component_range E length positive central hc k hk w hw hsum V G parentPort childPort i hi hb)

include hk in
 theorem child_component_range (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val+1=k e)
    (hb : w e i-1≤length e) :
    Set.range (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩)=
    Set.range (childEndEmbedding E V G parentPort childPort length e (w e i-1) hb) := by
  classical
  ext z
  cases z with
  | inl z =>
    rcases z with ⟨j,v⟩
    by_cases hj : j=root
    · subst j
      rw [component_range_root,child_range_old]
      have hn : i.val≠0 := by have := hk e; omega
      simp [hn,Ne.symm e.property]
    · rw [component_range_child (f := ⟨j,hj⟩),child_range_old]
      simp only [hi,and_true,Subtype.ext_iff]
      exact eq_comm
  | inr z =>
    rcases z with ⟨f,j⟩
    rw [component_range_internal,child_range_internal]
    by_cases hf : f=e
    · subst f
      simp only [eq_self_iff_true,true_and]
      have hs := hsum e
      have hl := packetPrefix_last (w e) hi
      have hp := hw e i
      have hj := j.isLt
      unfold centralLengths packetData OrderedBranchPacketData.ofRooted at hs
      dsimp only at hs
      split_ifs at hs ⊢ <;> omega
    · simp [hf,Ne.symm hf]

/-- A terminal child component is the actual child seed with its final
connector segment reversed, so the incoming boundary is its far tip. -/
noncomputable def childComponentIso (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val+1=k e)
    (hb : w e i-1≤length e) :
    packetPieceGraph E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ ≃g
      pendantGraph (G e.val) (childPort e) (w e i-1) :=
  equalRangeIso (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩)
    (childEndEmbedding E V G parentPort childPort length e (w e i-1) hb)
    (child_component_range E length positive central hc k hk w hw hsum V G parentPort childPort e i hi hb)

end ExactPath.DecoratedContraction
