import ExactPath.DecoratedStubEquiv

namespace ExactPath.DecoratedStub
open DecoratedContraction
universe u v
variable {I : Type u} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i≠root})
    (hc : E.parent central.val=root) (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)
    (q : I → ℕ) (length : {i : I // i≠root} → ℕ) (positive : ∀e,0<length e)

abbrev source := graph E (fun i => V i ⊕ Fin (q i))
  (fun i => pendantGraph (G i) (stubMark E central hc V parentPort childPort i) (q i))
  (parentStubPort E central V parentPort q) (childStubPort V childPort q) length

abbrev target := graph E V G parentPort childPort (total central q length)

include positive in
 theorem total_positive (e : {i : I // i≠root}) : 0<total central q length e := by
  have := positive e
  dsimp [total]
  omega

include positive in
 theorem old_adj_iff (x y : Σi,V i) :
    (graph E V G parentPort childPort length).Adj (.inl x) (.inl y) ↔
      ∃ h : x.1=y.1,(G x.1).Adj x.2 (h.symm ▸ y.2) := by
  change (_ ∨ _ ∨ _) ↔ _
  have hn : ∀e,length e≠0 := fun e => Nat.ne_of_gt (positive e)
  simp only [hn, false_and, exists_false, or_false]

include positive in
 theorem source_old_old (i j : I) (a : V i) (b : V j) :
    (source E central hc V G parentPort childPort q length).Adj
      (.inl ⟨i,.inl a⟩) (.inl ⟨j,.inl b⟩) ↔
    (target E central V G parentPort childPort q length).Adj (.inl ⟨i,a⟩) (.inl ⟨j,b⟩) := by
  rw [old_adj_iff E _ _ _ _ length positive,old_adj_iff E _ _ _ _ _ (total_positive central q length positive)]
  by_cases hij : i=j
  · subst j
    simp [pendantGraph]
  · simp [hij]

include positive in
 theorem source_old_stub (i j : I) (a : V i) (b : Fin (q j)) :
    (source E central hc V G parentPort childPort q length).Adj
      (.inl ⟨i,.inl a⟩) (.inl ⟨j,.inr b⟩) ↔
      (⟨i,a⟩ : Σi,V i)=⟨j,stubMark E central hc V parentPort childPort j⟩ ∧ b.val=0 := by
  rw [old_adj_iff E _ _ _ _ length positive]
  by_cases hij : i=j
  · subst j
    simp [pendantGraph]
  · have hn : (⟨i,a⟩ : Σi,V i)≠⟨j,stubMark E central hc V parentPort childPort j⟩ := by
      intro h
      exact hij (congrArg Sigma.fst h)
    simp [hij,hn]

 theorem mark_root_sigma :
    (⟨root,stubMark E central hc V parentPort childPort root⟩ : Σi,V i)=
      ⟨E.parent central.val,parentPort central⟩ := by
  calc
    _ = ⟨E.parent central.val,stubMark E central hc V parentPort childPort (E.parent central.val)⟩ := by rw [hc]
    _ = _ := by rw [stubMark_central]

include positive in
 theorem mapped_old_stub (i j : I) (a : V i) (b : Fin (q j)) :
    (target E central V G parentPort childPort q length).Adj (.inl ⟨i,a⟩)
      (vertexMap central V q length (.inl ⟨j,.inr b⟩)) ↔
      (⟨i,a⟩ : Σi,V i)=⟨j,stubMark E central hc V parentPort childPort j⟩ ∧ b.val=0 := by
  by_cases hj : j=root
  · subst j
    simp only [vertexMap,eq_self_iff_true,dite_true]
    change ((_ = _ ∧ b.val=0) ∨ (_ = _ ∧ b.val+1=total central q length central)) ↔ _
    rw [mark_root_sigma E central hc V parentPort childPort]
    have hb := b.isLt
    have hlen := positive central
    have hn : b.val+1≠total central q length central := by simp only [total,stubPrefix,ite_true]; omega
    simp only [hn,and_false,or_false]
  · simp only [vertexMap,dif_neg hj]
    rw [stubMark_nonroot E central hc V parentPort childPort ⟨j,hj⟩]
    change ((_ = _ ∧ stubPrefix central q ⟨j,hj⟩+length ⟨j,hj⟩+(q j-1-b.val)=0) ∨
      (_ = _ ∧ stubPrefix central q ⟨j,hj⟩+length ⟨j,hj⟩+(q j-1-b.val)+1=total central q length ⟨j,hj⟩)) ↔ _
    have hb := b.isLt
    have hlen := positive ⟨j,hj⟩
    have hn : stubPrefix central q ⟨j,hj⟩+length ⟨j,hj⟩+(q j-1-b.val)≠0 := by omega
    have he : stubPrefix central q ⟨j,hj⟩+length ⟨j,hj⟩+(q j-1-b.val)+1=total central q length ⟨j,hj⟩ ↔ b.val=0 := by dsimp [total]; omega
    simp only [hn,and_false,false_or,he]

end ExactPath.DecoratedStub
