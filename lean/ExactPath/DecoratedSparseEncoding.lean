import ExactPath.DecoratedSparseSpinePorts

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
variable {I : Type} [Fintype I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,0<k e)

noncomputable def pieceEncoding :
    RootedEdgeEncoding ((layout E length central hc).quotient k) ⟨central,⟨0,hk central⟩⟩ := by
  classical
  letI : Fintype (packetData E length).E := inferInstanceAs (Fintype {i : I // i≠root})
  apply centralEncoding (packetData E length) central ((packet_parent_none E length central).mpr hc) k hk
    (fun e => E.rank e.val)
  · intro e f h
    exact Subtype.ext (E.rank_injective h)
  · intro e
    have := E.parent_lt e.val e.property
    omega
  · intro e f hf
    have hp := (packet_parent_some E length e f).mp hf
    have hl := E.parent_lt e.val e.property
    rw [hp] at hl
    exact hl

@[simp] theorem pieceEncoding_parent :
    (pieceEncoding E length central hc k hk).parent=(layout E length central hc).vertexParent k hk := rfl

 theorem layout_root_unique (e : {i : I // i≠root}) :
    (layout E length central hc).parent e=none ↔ e=central := by
  classical
  by_cases he : e=central
  · simp [layout,centralSkeleton,he]
  · simp [layout,centralSkeleton,he]
    exact he

 theorem piece_spine_port_pair (w : ∀e,Fin (k e) → ℕ) (hw : ∀e i,0<w e i)
    (q : Σe,Fin (k e)) (hq : q≠⟨central,⟨0,hk central⟩⟩) :
    s(((layout E length central hc).packetPorts k w hw).left ((pieceEncoding E length central hc k hk).edge ⟨q,hq⟩),
      ((layout E length central hc).packetPorts k w hw).right ((pieceEncoding E length central hc k hk).edge ⟨q,hq⟩))=
    s((⟨(layout E length central hc).vertexParent k hk q,
      parentSpinePort (layout E length central hc) k hk central (layout_root_unique E length central hc) w hw q hq⟩ :
      Σp : Piece k,Fin (w p.1 p.2)),⟨q,⟨0,hw q.1 q.2⟩⟩) := by
  classical
  have hne : (layout E length central hc).vertexParent k hk q≠q := by
    intro he
    have hh := (pieceEncoding E length central hc k hk).parent_lt q hq
    change (pieceEncoding E length central hc k hk).rank ((layout E length central hc).vertexParent k hk q)<
      (pieceEncoding E length central hc k hk).rank q at hh
    rw [he] at hh
    omega
  have ha : (layout E length central hc).ParentAsymmetric :=
    rootedSkeleton_asymmetric E (fun e => length e+1) (fun e => Nat.succ_pos (length e))
      central ((packet_parent_none E length central).mpr hc)
  exact (layout E length central hc).packetPorts_edge k w ha hw hne
    (parentSpinePort_adj (layout E length central hc) k hk central (layout_root_unique E length central hc) w hw q hq)

end ExactPath.DecoratedSparse
