import ExactPath.DecoratedSparseEncoding

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction
variable {I : Type} [Fintype I] [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)

 theorem piece_parent_linear (e : {i : I // i≠root}) (i : Fin (k e)) (hi : i.val≠0) :
    (pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent ⟨e,i⟩=
      ⟨e,⟨i.val-1,by have := i.isLt; omega⟩⟩ := by
  simp only [pieceEncoding_parent, Skeleton.vertexParent,hi,dif_neg]
  simp only [dite_false]

 theorem piece_parent_first (e : {i : I // i≠root}) (he : e≠central) :
    (pieceEncoding E length central hc k (fun e => by have := hk e; omega)).parent
      ⟨e,⟨0,by have := hk e; omega⟩⟩=seedPiece central k hk (E.parent e.val) := by
  classical
  rw [pieceEncoding_parent]
  unfold Skeleton.vertexParent
  simp only [dif_pos rfl]
  have hs : (layout E length central hc).parent e=
      some (match (packetData E length).parent e with | none => (central,false) | some f => (f,true)) := by
    unfold layout centralSkeleton
    dsimp only
    split
    · rename_i hh
      exact (he hh).elim
    · congr 1
      cases hp : (packetData E length).parent e <;> rfl
  rw [hs]
  by_cases hp : E.parent e.val=root
  · have hn := (packet_parent_none E length e).mpr hp
    rw [hn,hp,seedPiece_root]
    rfl
  · let f : {i : I // i≠root} := ⟨E.parent e.val,hp⟩
    have hn := (packet_parent_some E length e f).mpr rfl
    rw [hn]
    change (layout E length central hc).endpoint k (fun e => by have := hk e; omega) f true=seedPiece central k hk f.val
    rw [seedPiece_nonroot]
    rfl

 theorem layout_parent_first (e : {i : I // i≠root}) (he : e≠central) :
    (layout E length central hc).parent e=
      some (match (packetData E length).parent e with | none => (central,false) | some f => (f,true)) := by
  classical
  unfold layout centralSkeleton
  dsimp only
  split
  · rename_i hh
    exact (he hh).elim
  · congr 1
    cases hp : (packetData E length).parent e <;> rfl

end ExactPath.DecoratedSparse
