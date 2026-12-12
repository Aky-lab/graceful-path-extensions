import ExactPath.TipGapFiniteIsoCertificate

namespace ExactPath.TipGap.Finite
set_option maxHeartbeats 0
universe u

/-- A bounded rooted catalogue with graph-level closure under every leaf
attachment. No canonical-key or isomorphism-class enumeration is assumed. -/
structure RootedCatalogue (K : ℕ) where
  count : ℕ → ℕ
  code : ∀ n, Fin (count n) → ParentCode n
  good : ∀ n, n ≤ K → ∀ i, GoodParent (code n i)
  base : Fin (count 0)
  closed : ∀ n, n < K → ∀ i : Fin (count n), ∀ v : Fin (n+1),
    ∃ j : Fin (count (n+1)), ∃ e : codeGraph (appendParent (code n i) v) ≃g codeGraph (code (n+1) j),
      e 0=0

/-- A one-vertex encoded graph is every actual singleton graph, root included. -/
noncomputable def singletonCodeIso {V : Type u} [Subsingleton V] (G : SimpleGraph V)
    (r : V) (p : ParentCode 0) : codeGraph p ≃g G where
  toEquiv := Equiv.ofBijective (fun _ : Fin 1 => r) ⟨
    fun x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega), fun v => ⟨0,Subsingleton.elim _ _⟩⟩
  map_rel_iff' := by
    intro x y
    have hxy : x=y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
    subst y
    simp

@[simp] theorem singletonCodeIso_root {V : Type u} [Subsingleton V] (G : SimpleGraph V)
    (r : V) (p : ParentCode 0) : singletonCodeIso G r p 0 = r := rfl

/-- Complete graph-isomorphism coverage follows from the existing unrestricted
rooted leaf-induction theorem and the checked closure table. -/
theorem RootedCatalogue.complete {K : ℕ} (C : RootedCatalogue K)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (r : V) (hG : G.IsTree)
    (hsize : Nat.card V ≤ K+1) :
    ∃ n, n ≤ K ∧ ∃ i : Fin (C.count n), ∃ e : codeGraph (C.code n i) ≃g G, e 0=r := by
  let P : (V : Type u) → SimpleGraph V → V → Prop := fun V G r =>
    Nat.card V ≤ K+1 → ∃ n, n ≤ K ∧ ∃ i : Fin (C.count n),
      ∃ e : codeGraph (C.code n i) ≃g G, e 0=r
  have hh : P V G r := by
    apply rooted_tree_leaf_induction P (hiso := ?_) (hsingle := ?_) (hleaf := ?_) G r hG
    · intro V W G H e r h hs
      obtain ⟨n,hn,i,f,hf⟩ := h (by rw [Nat.card_congr e.toEquiv]; exact hs)
      exact ⟨n,hn,i,f.trans e,by simpa using congrArg e hf⟩
    · intro V _ _ G r _
      exact ⟨0,Nat.zero_le _,C.base,singletonCodeIso G r _,rfl⟩
    · intro V _ G r a _ h hs
      have hcard : Nat.card (V ⊕ Fin 1) = Nat.card V+1 := by rw [Nat.card_sum]; simp
      obtain ⟨n,hn,i,e,he⟩ := h (by rw [hcard] at hs; omega)
      have hV : Nat.card V=n+1 := by
        rw [← Nat.card_congr e.toEquiv]
        simp
      have hlt : n<K := by rw [hcard,hV] at hs; omega
      let v : Fin (n+1) := e.symm a
      obtain ⟨j,f,hf⟩ := C.closed n hlt i v
      let g := appendGraphIso (C.good n hn i) v
      let b := bridgeGraphCongr e (RelIso.refl (⊥ : SimpleGraph (Fin 1)).Adj) v 0
      have hv : e v=a := e.apply_symm_apply a
      have hf0 : f.symm 0=0 := by
        apply f.injective
        simpa using hf.symm
      have hg0 : g.symm 0=Sum.inl 0 := by
        apply g.injective
        simp [g]
      refine ⟨n+1,by omega,j,?_⟩
      have result : ∃ d : codeGraph (C.code (n+1) j) ≃g
          bridgeGraph G (⊥ : SimpleGraph (Fin 1)) (e v) 0, d 0=Sum.inl r := by
        refine ⟨(f.symm.trans g.symm).trans b,?_⟩
        change b (g.symm (f.symm 0))=Sum.inl r
        rw [hf0,hg0]
        change Sum.inl (e 0)=Sum.inl r
        rw [he]
      exact hv ▸ result
  exact hh hsize

end ExactPath.TipGap.Finite
