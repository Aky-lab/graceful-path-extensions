import ExactPath.ComparableContractionAllocation
import ExactPath.DecoratedSparseEncoding
import ExactPath.PacketContractionRooted

namespace ExactPath.DecoratedSparse
open PacketContraction DecoratedContraction QuotientPacket
attribute [local instance] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ)

noncomputable def groupIndex : {i : I // i≠root} ≃ Fin (Fintype.card {i : I // i≠root}) :=
  Fintype.equivFin _

noncomputable def allocationName {h : ℕ} (g : GracefulLabeling ((layout E length central hc).quotient k) h) :=
  ComparableContraction.depthName (groupIndex (I:=I) (root:=root)) k (depth g)

def groupSize (m : I → ℕ) (e : {i : I // i≠root}) :=
  length e+(m e.val+1)+(if e=central then m root+1 else 0)

noncomputable def namedGroupSize (m : I → ℕ) (j : Fin (Fintype.card {i : I // i≠root})) :=
  groupSize length central m ((groupIndex (I:=I) (root:=root)).symm j)

 theorem allocationName_count {h : ℕ} (g : GracefulLabeling ((layout E length central hc).quotient k) h)
    (j : Fin (Fintype.card {i : I // i≠root})) :
    (∑i,if allocationName E length central hc k g i=j then (1:ℕ) else 0)=
      k ((groupIndex (I:=I) (root:=root)).symm j) :=
  ComparableContraction.depth_name_counts _ k (depth g) j

noncomputable local instance : Fintype (packetData E length).E :=
  inferInstanceAs (Fintype {i : I // i≠root})

 theorem layout_degree [DecidableRel ((layout E length central hc).quotient k).Adj] (x : Piece k) :
    ((layout E length central hc).quotient k).degree x≤2*Fintype.card {i : I // i≠root} := by
  classical
  have hh := rooted_quotient_degree E (fun e => length e+1) (fun e => Nat.succ_pos (length e))
    central ((packet_parent_none E length central).mpr hc) k x
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hh ⊢
  rw [← Nat.card_congr E.edgeEquiv] at hh
  rw [Nat.card_eq_fintype_card (α := {i : I // i≠root})] at hh
  exact hh

 theorem corrected_group_total {h H : ℕ} {p : Fin (h+1) → ℕ}
    {d : Fin (Fintype.card {i : I // i≠root}) → ℤ}
    (g : GracefulLabeling ((layout E length central hc).quotient k) h) (m : I → ℕ)
    (R : CorrectedComparableBaseline (allocationName E length central hc k g) H p
      (namedGroupSize length central m) d) (e : {i : I // i≠root}) :
    (∑ j : Fin (k e), (R.lower (depth g (⟨e,j⟩ : Piece k)) + R.upper (depth g (⟨e,j⟩ : Piece k))))=groupSize length central m e := by
  have hh := (ComparableContraction.corrected_piece_totals (groupIndex (I:=I) (root:=root)) k (depth g) H p _ d R).2 e
  simpa only [namedGroupSize,Equiv.symm_apply_apply] using hh

end ExactPath.DecoratedSparse
