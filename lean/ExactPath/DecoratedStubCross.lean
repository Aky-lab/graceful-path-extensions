import ExactPath.DecoratedStubAdjacency
import ExactPath.DecoratedStubPortEqualities

namespace ExactPath.DecoratedStub
open DecoratedContraction
universe u v
variable {I : Type u} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i≠root})
    (hc : E.parent central.val=root) (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)
    (q : I → ℕ) (length : {i : I // i≠root} → ℕ)

 theorem mapped_old_middle (i : I) (a : V i) (e : {i : I // i≠root}) (b : Fin (length e)) :
    (target E central V G parentPort childPort q length).Adj (.inl ⟨i,a⟩)
      (vertexMap central V q length (.inr ⟨e,b⟩)) ↔
    (source E central hc V G parentPort childPort q length).Adj (.inl ⟨i,.inl a⟩) (.inr ⟨e,b⟩) := by
  change ((_ = _ ∧ stubPrefix central q e+b.val=0) ∨ (_ = _ ∧ stubPrefix central q e+b.val+1=total central q length e)) ↔
    ((_ = _ ∧ b.val=0) ∨ (_ = _ ∧ b.val+1=length e))
  have hb := b.isLt
  have he : stubPrefix central q e+b.val+1=total central q length e ↔ b.val+1=length e ∧ q e.val=0 := by dsimp [total]; omega
  rw [he]
  unfold parentStubPort childStubPort
  rw [old_end_sigma_eq V q]
  by_cases h : e=central
  · subst e
    simp only [ite_true,old_end_sigma_eq V q,stubPrefix, hc]
    have hz : q root+b.val=0 ↔ q root=0 ∧ b.val=0 := Nat.add_eq_zero_iff
    rw [hz]
    tauto
  · simp only [if_neg h,old_sigma_eq V q,stubPrefix,if_neg h,Nat.zero_add]
    tauto

 theorem mapped_stub_middle (i : I) (a : Fin (q i)) (e : {i : I // i≠root}) (b : Fin (length e)) :
    (target E central V G parentPort childPort q length).Adj
      (vertexMap central V q length (.inl ⟨i,.inr a⟩))
      (vertexMap central V q length (.inr ⟨e,b⟩)) ↔
    (source E central hc V G parentPort childPort q length).Adj (.inl ⟨i,.inr a⟩) (.inr ⟨e,b⟩) := by
  have ha := a.isLt
  have hb := b.isLt
  have hsource : (source E central hc V G parentPort childPort q length).Adj (.inl ⟨i,.inr a⟩) (.inr ⟨e,b⟩) ↔
      (e=central ∧ i=root ∧ a.val+1=q root ∧ b.val=0) ∨ (i=e.val ∧ a.val+1=q e.val ∧ b.val+1=length e) := by
    change ((_ = _ ∧ b.val=0) ∨ (_ = _ ∧ b.val+1=length e)) ↔ _
    unfold parentStubPort childStubPort
    rw [stub_end_sigma_eq V q]
    by_cases he : e=central
    · subst e
      simp only [ite_true,stub_end_sigma_eq V q,hc,eq_self_iff_true,true_and]
      tauto
    · simp only [if_neg he,stub_old_sigma_ne V q,false_and,false_or,he,ite_false]
      tauto
  rw [hsource]
  by_cases hi : i=root
  · subst i
    simp only [vertexMap,eq_self_iff_true,dite_true]
    change (central=e ∧ (_ ∨ _)) ↔ _
    by_cases he : e=central
    · subst e
      simp only [eq_self_iff_true,true_and,stubPrefix,ite_true,Ne.symm central.property,false_and,or_false]
      omega
    · simp [he,Ne.symm he,Ne.symm e.property]
  · simp only [vertexMap,dif_neg hi]
    change ((⟨i,hi⟩ : {i : I // i≠root})=e ∧ (_ ∨ _)) ↔ _
    by_cases he : (⟨i,hi⟩ : {i : I // i≠root})=e
    · subst e
      simp only [eq_self_iff_true,true_and,hi,false_and,and_false,false_or]
      omega
    · have hn : i≠e.val := by intro hv; apply he; exact Subtype.ext hv
      simp [he,hi,hn]

end ExactPath.DecoratedStub
