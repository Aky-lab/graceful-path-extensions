import ExactPath.DecoratedStubAdjacency

namespace ExactPath.DecoratedStub
open DecoratedContraction
universe u v
variable {I : Type u} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i≠root})
    (hc : E.parent central.val=root) (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)
    (q : I → ℕ) (length : {i : I // i≠root} → ℕ) (positive : ∀e,0<length e)

include positive in
 theorem source_stub_stub (i j : I) (a : Fin (q i)) (b : Fin (q j)) :
    (source E central hc V G parentPort childPort q length).Adj
      (.inl ⟨i,.inr a⟩) (.inl ⟨j,.inr b⟩) ↔ i=j ∧ (a.val+1=b.val ∨ b.val+1=a.val) := by
  rw [old_adj_iff E _ _ _ _ length positive]
  by_cases hij : i=j
  · subst j
    simp [pendantGraph,SimpleGraph.pathGraph_adj]
  · simp [hij]

include positive in
 theorem mapped_stub_stub (i j : I) (a : Fin (q i)) (b : Fin (q j)) :
    (target E central V G parentPort childPort q length).Adj
      (vertexMap central V q length (.inl ⟨i,.inr a⟩))
      (vertexMap central V q length (.inl ⟨j,.inr b⟩)) ↔ i=j ∧ (a.val+1=b.val ∨ b.val+1=a.val) := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hi : i=root
  · subst i
    by_cases hj : j=root
    · subst j
      simp [vertexMap,target,graph]
    · simp only [vertexMap,eq_self_iff_true,dite_true,dif_neg hj]
      change (central=⟨j,hj⟩ ∧ (_ ∨ _)) ↔ _
      by_cases he : central=(⟨j,hj⟩ : {i : I // i≠root})
      · have hv : central.val=j := congrArg Subtype.val he
        have hp : stubPrefix central q ⟨j,hj⟩=q root := by simp [stubPrefix,he.symm]
        have hl := positive ⟨j,hj⟩
        constructor
        · rintro ⟨_,hh⟩
          dsimp only at hh
          omega
        · intro hh
          exact (hj hh.1.symm).elim
      · simp [he,Ne.symm hj]
  · by_cases hj : j=root
    · subst j
      simp only [vertexMap,dif_neg hi,eq_self_iff_true,dite_true]
      change ((⟨i,hi⟩ : {i : I // i≠root})=central ∧ (_ ∨ _)) ↔ _
      by_cases he : (⟨i,hi⟩ : {i : I // i≠root})=central
      · have hp : stubPrefix central q ⟨i,hi⟩=q root := by simp [stubPrefix,he]
        have hl := positive ⟨i,hi⟩
        constructor
        · rintro ⟨_,hh⟩
          dsimp only at hh
          omega
        · intro hh
          exact (hi hh.1).elim
      · simp [he,hi]
    · simp only [vertexMap,dif_neg hi,dif_neg hj]
      change ((⟨i,hi⟩ : {i : I // i≠root})=⟨j,hj⟩ ∧ (_ ∨ _)) ↔ _
      by_cases hij : i=j
      · subst j
        simp only [eq_self_iff_true,true_and]
        omega
      · have he : (⟨i,hi⟩ : {i : I // i≠root})≠⟨j,hj⟩ := fun h => hij (congrArg Subtype.val h)
        simp [he,hij]

 theorem mapped_middle_middle (e f : {i : I // i≠root}) (a : Fin (length e)) (b : Fin (length f)) :
    (target E central V G parentPort childPort q length).Adj
      (vertexMap central V q length (.inr ⟨e,a⟩))
      (vertexMap central V q length (.inr ⟨f,b⟩)) ↔
    (source E central hc V G parentPort childPort q length).Adj (.inr ⟨e,a⟩) (.inr ⟨f,b⟩) := by
  change (e=f ∧ (stubPrefix central q e+a.val+1=stubPrefix central q f+b.val ∨
    stubPrefix central q f+b.val+1=stubPrefix central q e+a.val)) ↔ (e=f ∧ (a.val+1=b.val ∨ b.val+1=a.val))
  by_cases h : e=f
  · subst f
    simp only [eq_self_iff_true,true_and]
    omega
  · simp [h]

end ExactPath.DecoratedStub
