import ExactPath.DecoratedStubMarks

namespace ExactPath.DecoratedStub
universe u v
theorem end_eq_old {A : Type v} (r : A) (n : ℕ) (h : n=0) : pendantEnd r n=Sum.inl r := by
  subst n
  rfl

theorem end_eq_tip {A : Type v} (r : A) (n : ℕ) (h : 0<n) : pendantEnd r n=pendantTip n h := by
  cases n with
  | zero => omega
  | succ n => rfl

variable {I : Type u} [DecidableEq I] (V : I → Type v) (q : I → ℕ)

 theorem old_sigma_eq (i j : I) (a : V i) (b : V j) :
    (⟨i,Sum.inl a⟩ : Σi,V i ⊕ Fin (q i))=⟨j,Sum.inl b⟩ ↔
      (⟨i,a⟩ : Σi,V i)=⟨j,b⟩ := by
  by_cases h : i=j
  · subst j
    simp
  · have hn : ∀(x : V i ⊕ Fin (q i)) (y : V j ⊕ Fin (q j)),(⟨i,x⟩ : Σi,V i ⊕ Fin (q i))≠⟨j,y⟩ := by
      intro x y he
      exact h (congrArg Sigma.fst he)
    have hn' : (⟨i,a⟩ : Σi,V i)≠⟨j,b⟩ := fun he => h (congrArg Sigma.fst he)
    simp [hn,hn']

 theorem old_stub_sigma_ne (i j : I) (a : V i) (b : Fin (q j)) :
    (⟨i,Sum.inl a⟩ : Σi,V i ⊕ Fin (q i))≠⟨j,Sum.inr b⟩ := by
  intro h
  have hij := congrArg Sigma.fst h
  dsimp at hij
  subst j
  simpa using h

 theorem stub_old_sigma_ne (i j : I) (a : Fin (q i)) (b : V j) :
    (⟨i,Sum.inr a⟩ : Σi,V i ⊕ Fin (q i))≠⟨j,Sum.inl b⟩ :=
  Ne.symm (old_stub_sigma_ne V q j i b a)

 theorem old_end_sigma_eq (i j : I) (a : V i) (b : V j) :
    (⟨i,Sum.inl a⟩ : Σi,V i ⊕ Fin (q i))=⟨j,pendantEnd b (q j)⟩ ↔
      (⟨i,a⟩ : Σi,V i)=⟨j,b⟩ ∧ q j=0 := by
  by_cases hn : q j=0
  · have hend : pendantEnd b (q j)=Sum.inl b := end_eq_old b (q j) hn
    rw [hend]
    simpa only [hn,and_true] using old_sigma_eq V q i j a b
  · have hp : 0<q j := Nat.pos_of_ne_zero hn
    have hend : pendantEnd b (q j)=pendantTip (q j) hp := end_eq_tip b (q j) hp
    rw [hend]
    simp only [pendantTip,old_stub_sigma_ne V q,hn,and_false]

 theorem stub_end_sigma_eq (i j : I) (a : Fin (q i)) (b : V j) :
    (⟨i,Sum.inr a⟩ : Σi,V i ⊕ Fin (q i))=⟨j,pendantEnd b (q j)⟩ ↔
      i=j ∧ a.val+1=q j := by
  by_cases hij : i=j
  · subst j
    have hp : 0<q i := by have := a.isLt; omega
    have hend : pendantEnd b (q i)=pendantTip (q i) hp := end_eq_tip b (q i) hp
    rw [hend]
    simp only [Sigma.mk.inj_iff,heq_eq_eq,eq_self_iff_true,true_and,pendantTip,Sum.inr.injEq,Fin.ext_iff,pathLast]
    have := a.isLt
    omega
  · have hn : (⟨i,Sum.inr a⟩ : Σi,V i ⊕ Fin (q i))≠⟨j,pendantEnd b (q j)⟩ := fun h => hij (congrArg Sigma.fst h)
    simp [hn,hij]

end ExactPath.DecoratedStub
