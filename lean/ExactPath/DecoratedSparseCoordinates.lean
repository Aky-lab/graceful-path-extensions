import ExactPath.DecoratedContractionPreservation

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
attribute [local instance] Classical.propDecidable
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

 theorem forgetSource_internal_iff (z : Vertex V length) (e : {i : I // i≠root}) (j : Fin (length e)) :
    forgetSource length V z=.inr ⟨e,j⟩ ↔ z=.inr ⟨e,j⟩ := by
  cases z <;> simp [forgetSource]

 theorem component_source_internal (p : Piece k) (x : Fin (w p.1 p.2))
    (v : packetFiber E length positive central hc k w hw hsum V ⟨p,x⟩)
    (e : {i : I // i≠root}) (j : Fin (length e))
    (h : packetSpineIso E length positive central hc k w hw hsum ⟨p,x⟩=.inr ⟨e,j⟩) :
    componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort p ⟨x,v⟩=
      .inr ⟨e,j⟩ := by
  apply (forgetSource_internal_iff length V _ e j).mp
  exact (packetReassemble_forget E length positive central hc k w hw hsum V G parentPort childPort p x v).trans h

 theorem ordinaryComponentIso_coordinate (e : {i : I // i≠root}) (i : Fin (k e))
    (hfirst : ¬(e=central ∧ i.val=0)) (hlast : i.val+1≠k e)
    (start : ℕ) (hstart : start+(if e=central then 1 else 0)=packetPrefix (w e) i)
    (hb : start+w e i≤length e) (x : Fin (w e i))
    (v : packetFiber E length positive central hc k w hw hsum V ⟨⟨e,i⟩,x⟩) :
    ordinaryComponentIso E length positive central hc k w hw hsum V G parentPort childPort e i hfirst hlast start hstart hb ⟨x,v⟩=x := by
  let j : Fin (length e) := ⟨start+x.val,by have := x.isLt; omega⟩
  have hj : packetSpineIso E length positive central hc k w hw hsum ⟨⟨e,i⟩,x⟩=.inr ⟨e,j⟩ := by
    apply (packetSpine_internal_iff E length positive central hc k w hw hsum e e i x j).mpr
    exact ⟨rfl,by dsimp [j]; omega⟩
  apply (segmentEmbedding E V G parentPort childPort length e start (w e i) hb).injective
  rw [ordinaryComponentIso_source]
  exact component_source_internal E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ x v e j hj

 theorem childComponentIso_entry (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val+1=k e)
    (hb : w e i-1≤length e) (ht : 1<w e i) (x : Fin (w e i)) (hx : x.val=0)
    (v : packetFiber E length positive central hc k w hw hsum V ⟨⟨e,i⟩,x⟩) :
    childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hi hb ⟨x,v⟩=
      pendantTip (w e i-1) (by omega) := by
  let j : Fin (length e) := ⟨length e-(w e i-1),by omega⟩
  have hj : packetSpineIso E length positive central hc k w hw hsum ⟨⟨e,i⟩,x⟩=.inr ⟨e,j⟩ := by
    apply (packetSpine_internal_iff E length positive central hc k w hw hsum e e i x j).mpr
    refine ⟨rfl,?_⟩
    have hp := packetPrefix_last (w e) hi
    have hs := hsum e
    unfold centralLengths packetData OrderedBranchPacketData.ofRooted at hs
    dsimp only at hs
    dsimp [j]
    split_ifs at hs ⊢ <;> omega
  apply (childEndEmbedding E V G parentPort childPort length e (w e i-1) hb).injective
  rw [childComponentIso_source]
  refine (component_source_internal E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ x v e j hj).trans ?_
  apply congrArg Sum.inr
  apply congrArg (Sigma.mk e)
  apply Fin.ext
  change length e-(w e i-1)=length e-((w e i-1-1)+1)
  omega

 theorem parentComponentIso_tip (i : Fin (k central)) (hi : i.val=0)
    (hb : w central i-1≤length central) (ht : 1<w central i)
    (x : Fin (w central i)) (hx : x.val+1=w central i)
    (v : packetFiber E length positive central hc k w hw hsum V ⟨⟨central,i⟩,x⟩) :
    parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi hb ⟨x,v⟩=
      pendantTip (w central i-1) (by omega) := by
  let j : Fin (length central) := ⟨w central i-2,by omega⟩
  have hj : packetSpineIso E length positive central hc k w hw hsum ⟨⟨central,i⟩,x⟩=.inr ⟨central,j⟩ := by
    apply (packetSpine_internal_iff E length positive central hc k w hw hsum central central i x j).mpr
    refine ⟨rfl,?_⟩
    rw [packetPrefix_zero (w central) hi]
    simp only [ite_true]
    dsimp [j]
    omega
  apply (parentEndEmbedding E V G parentPort childPort length central (w central i-1) hb).injective
  rw [parentComponentIso_source]
  refine (component_source_internal E length positive central hc k w hw hsum V G parentPort childPort ⟨central,i⟩ x v central j hj).trans ?_
  apply congrArg Sum.inr
  apply congrArg (Sigma.mk central)
  apply Fin.ext
  change w central i-2=w central i-1-1
  omega

 theorem childComponentIso_old (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val+1=k e)
    (hb : w e i-1≤length e) (x : Fin (w e i)) (hx : x.val+1=w e i)
    (v : packetFiber E length positive central hc k w hw hsum V ⟨⟨e,i⟩,x⟩) :
    ∃ a : V e.val,childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hi hb ⟨x,v⟩=.inl a := by
  have hs := childComponentIso_source E length positive central hc k hk w hw hsum V G parentPort childPort e i hi hb ⟨x,v⟩
  have hf := packetReassemble_forget E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ x v
  have hp := (packetSpine_child_iff E length positive central hc k w hw hsum e e i x).mpr ⟨rfl,hi,hx⟩
  cases he : childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hi hb ⟨x,v⟩ with
  | inl a => exact ⟨a,rfl⟩
  | inr a =>
    rw [he] at hs
    have hbad := (congrArg (forgetSource length V) hs).trans (hf.trans hp)
    cases hbad

 theorem parentComponentIso_old (i : Fin (k central)) (hi : i.val=0)
    (hb : w central i-1≤length central) (x : Fin (w central i)) (hx : x.val=0)
    (v : packetFiber E length positive central hc k w hw hsum V ⟨⟨central,i⟩,x⟩) :
    ∃ a : V (E.parent central.val),parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi hb ⟨x,v⟩=.inl a := by
  have hs := parentComponentIso_source E length positive central hc k hk w hw hsum V G parentPort childPort i hi hb ⟨x,v⟩
  have hf := packetReassemble_forget E length positive central hc k w hw hsum V G parentPort childPort ⟨central,i⟩ x v
  have hp := (packetSpine_root_iff E length positive central hc k w hw hsum central i x).mpr ⟨rfl,hi,hx⟩
  cases he : parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi hb ⟨x,v⟩ with
  | inl a => exact ⟨a,rfl⟩
  | inr a =>
    rw [he] at hs
    have hbad := (congrArg (forgetSource length V) hs).trans (hf.trans hp)
    cases hbad

 theorem childComponentIso_of_source (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val+1=k e)
    (hb : w e i-1≤length e)
    (z : Σx : Fin (w e i),packetFiber E length positive central hc k w hw hsum V ⟨⟨e,i⟩,x⟩)
    (v : V e.val)
    (hz : componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,i⟩ z=.inl ⟨e.val,v⟩) :
    childComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort e i hi hb z=.inl v := by
  apply (childEndEmbedding E V G parentPort childPort length e (w e i-1) hb).injective
  rw [childComponentIso_source]
  exact hz

 theorem parentComponentIso_of_source (i : Fin (k central)) (hi : i.val=0)
    (hb : w central i-1≤length central)
    (z : Σx : Fin (w central i),packetFiber E length positive central hc k w hw hsum V ⟨⟨central,i⟩,x⟩)
    (v : V (E.parent central.val))
    (hz : componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨central,i⟩ z=.inl ⟨E.parent central.val,v⟩) :
    parentComponentIso E length positive central hc k hk w hw hsum V G parentPort childPort i hi hb z=.inl v := by
  apply (parentEndEmbedding E V G parentPort childPort length central (w central i-1) hb).injective
  rw [parentComponentIso_source]
  exact hz

end ExactPath.DecoratedSparse
