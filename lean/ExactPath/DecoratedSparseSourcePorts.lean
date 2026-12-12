import ExactPath.DecoratedSparseComputedPorts
import ExactPath.DecoratedSparseCoordinates
import ExactPath.DecoratedSparseParentKinds

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
universe v
variable {I : Type} [Fintype I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,0<k e) (w : ∀e,Fin (k e) → ℕ)
    (hw : ∀e i,0<w e i)
    (hsum : ∀e,∑i,w e i=centralLengths (packetData E length) central e)
    (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)


 theorem computed_sources_adj (q : Piece k) (hq : q≠⟨central,⟨0,hk central⟩⟩) :
    (graph E V G parentPort childPort length).Adj
      (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort
        ((pieceEncoding E length central hc k hk).parent q)
        (computedExit E length positive central hc k hk w hw hsum V parentPort childPort q hq))
      (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort q
        (computedEntry E length positive central hc k hk w hw hsum V parentPort childPort q hq)) := by
  apply (packetReassembleIso E length positive central hc k w hw hsum V G parentPort childPort).map_adj_iff.mpr
  have hb := QuotientPacket.bridge _ _
    (packetPieceGraph E length positive central hc k w hw hsum V G parentPort childPort)
    (packetBridgePorts E length positive central hc k w hw hsum V parentPort childPort)
    ((pieceEncoding E length central hc k hk).edge ⟨q,hq⟩)
  rcases Sym2.eq_iff.mp (computed_port_pair E length positive central hc k hk w hw hsum V parentPort childPort q hq) with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simpa only [h1,h2] using hb
  · simpa only [h1,h2] using hb.symm

 theorem computedEntry_first_source (e : {i : I // i≠root}) (he : e≠central)
    (hq : (⟨e,⟨0,hk e⟩⟩ : Piece k)≠⟨central,⟨0,hk central⟩⟩) :
    componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort ⟨e,⟨0,hk e⟩⟩
      (computedEntry E length positive central hc k hk w hw hsum V parentPort childPort ⟨e,⟨0,hk e⟩⟩ hq)=
        .inr ⟨e,⟨0,positive e⟩⟩ := by
  apply component_source_internal
  apply (packetSpine_internal_iff E length positive central hc k w hw hsum e e ⟨0,hk e⟩ ⟨0,hw e _⟩ ⟨0,positive e⟩).mpr
  exact ⟨rfl,by simp [packetPrefix_zero,he]⟩

 theorem computedExit_first_forget (e : {i : I // i≠root}) (he : e≠central)
    (hq : (⟨e,⟨0,hk e⟩⟩ : Piece k)≠⟨central,⟨0,hk central⟩⟩) :
    forgetSource length V
      (componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort
        ((pieceEncoding E length central hc k hk).parent ⟨e,⟨0,hk e⟩⟩)
        (computedExit E length positive central hc k hk w hw hsum V parentPort childPort ⟨e,⟨0,hk e⟩⟩ hq))=
      .inl ⟨E.parent e.val,PUnit.unit⟩ := by
  classical
  refine (packetReassemble_forget E length positive central hc k w hw hsum V G parentPort childPort
    ((pieceEncoding E length central hc k hk).parent ⟨e,⟨0,hk e⟩⟩)
    (exitCoordinate E length central hc k hk w hw ⟨e,⟨0,hk e⟩⟩ hq) _).trans ?_
  obtain ⟨b,hb,hp,hx⟩ := parentSpinePort_first (layout E length central hc) k hk central
    (layout_root_unique E length central hc) w hw ⟨e,⟨0,hk e⟩⟩ hq rfl
  have hh := layout_parent_first E length central hc e he
  by_cases hr : E.parent e.val=root
  · rw [(packet_parent_none E length e).mpr hr] at hh
    have hb' := Option.some.inj (hh.symm.trans hb)
    have hf := congrArg Prod.fst hb'
    have hbit := congrArg Prod.snd hb'
    dsimp only at hf hbit
    subst b
    rw [hr]
    apply (packetSpine_root_iff E length positive central hc k w hw hsum _ _ _).mpr
    exact ⟨hf.symm,hp,hx⟩
  · let f : {i : I // i≠root} := ⟨E.parent e.val,hr⟩
    rw [(packet_parent_some E length e f).mpr rfl] at hh
    have hb' := Option.some.inj (hh.symm.trans hb)
    have hf := congrArg Prod.fst hb'
    have hbit := congrArg Prod.snd hb'
    dsimp only at hf hbit
    subst b
    apply (packetSpine_child_iff E length positive central hc k w hw hsum _ f _ _).mpr
    exact ⟨hf.symm,hp,hx⟩

 theorem computedExit_first_source (e : {i : I // i≠root}) (he : e≠central)
    (hq : (⟨e,⟨0,hk e⟩⟩ : Piece k)≠⟨central,⟨0,hk central⟩⟩) :
    componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort
      ((pieceEncoding E length central hc k hk).parent ⟨e,⟨0,hk e⟩⟩)
      (computedExit E length positive central hc k hk w hw hsum V parentPort childPort ⟨e,⟨0,hk e⟩⟩ hq)=
      .inl ⟨E.parent e.val,parentPort e⟩ := by
  have ha := computed_sources_adj E length positive central hc k hk w hw hsum V G parentPort childPort ⟨e,⟨0,hk e⟩⟩ hq
  rw [computedEntry_first_source E length positive central hc k hk w hw hsum V G parentPort childPort e he hq] at ha
  have hf := computedExit_first_forget E length positive central hc k hk w hw hsum V G parentPort childPort e he hq
  generalize hz : componentEmbedding E length positive central hc k w hw hsum V G parentPort childPort
      ((pieceEncoding E length central hc k hk).parent ⟨e,⟨0,hk e⟩⟩)
      (computedExit E length positive central hc k hk w hw hsum V parentPort childPort ⟨e,⟨0,hk e⟩⟩ hq)=z
  have ha' : (graph E V G parentPort childPort length).Adj z (.inr ⟨e,⟨0,positive e⟩⟩) :=
    Eq.mp (congrArg (fun z => (graph E V G parentPort childPort length).Adj z (.inr ⟨e,⟨0,positive e⟩⟩)) hz) ha
  have hf' := (congrArg (forgetSource length V) hz).symm.trans hf
  cases z with
  | inr z => cases hf'
  | inl z =>
    rcases ha' with ⟨hp,_⟩ | ⟨hp,_⟩
    · exact congrArg Sum.inl hp
    · rw [hp] at hf'
      have hh := congrArg (fun z => match z with | Sum.inl a => a.1 | Sum.inr _ => root) hf'
      exact (parent_ne_child E e hh.symm).elim

end ExactPath.DecoratedSparse
