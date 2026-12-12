import ExactPath.DecoratedSparseSeeds

namespace ExactPath.DecoratedSparse
universe u

 theorem dependent_map_eq_cast {I : Type} {A B : I → Type} (f : ∀i,A i → B i)
    {i j : I} (h : i=j) (x : A i) (y : B j)
    (hy : f j (Eq.mp (congrArg A h) x)=y) :
    f i x=Eq.mp (congrArg B h.symm) y := by
  subst j
  exact hy

 theorem dependent_apply_cast {I : Type} {A : I → Type} {B : Type}
    (f : ∀i,A i → B) {i j : I} (h : i=j) (x : A i) :
    f j (Eq.mp (congrArg A h) x)=f i x := by
  subst j
  rfl

 theorem sigma_cast_eq {I : Type} (V : I → Type) {i j : I} (h : i=j) (v : V i) :
    (⟨i,v⟩ : Σi,V i)=⟨j,Eq.mp (congrArg V h) v⟩ := by
  subst j
  rfl

 theorem dependent_cast_inl {I : Type} (V : I → Type) (n : I → ℕ)
    {i j : I} (h : i=j) (v : V i) :
    Eq.mp (congrArg (fun i => V i ⊕ Fin (n i)) h) (.inl v)=
      .inl (Eq.mp (congrArg V h) v) := by
  subst j
  rfl

noncomputable def seedIsoCast {A : Type} (H : SimpleGraph A) (s s' : SeedData)
    (h : s=s') (t : ℕ) (f : H ≃g pendantGraph s.graph s.mark t) :
    H ≃g pendantGraph s'.graph s'.mark t := h ▸ f

 theorem seedIsoCast_tip {A : Type} (H : SimpleGraph A) (s s' : SeedData)
    (h : s=s') (t : ℕ) (ht : 0<t) (f : H ≃g pendantGraph s.graph s.mark t)
    (x : A) (hx : f x=pendantTip t ht) :
    seedIsoCast H s s' h t f x=pendantTip t ht := by
  subst s'
  exact hx

 theorem seedIsoCast_old {A : Type} (H : SimpleGraph A) (s s' : SeedData)
    (h : s=s') (t : ℕ) (f : H ≃g pendantGraph s.graph s.mark t)
    (x : A) (v : s.Vertex) (hx : f x=.inl v) :
    seedIsoCast H s s' h t f x=.inl (Eq.mp (congrArg SeedData.Vertex h) v) := by
  subst s'
  exact hx

def pendantRewidthIso {V : Type u} (G : SimpleGraph V) (r : V) (a b : ℕ) (h : a=b) :
    pendantGraph G r a ≃g pendantGraph G r b := by
  subst b
  exact SimpleGraph.Iso.refl

@[simp] theorem pendantRewidthIso_old {V : Type u} (G : SimpleGraph V) (r : V)
    (a b : ℕ) (h : a=b) (v : V) : pendantRewidthIso G r a b h (.inl v)=.inl v := by
  subst b
  rfl

@[simp] theorem pendantRewidthIso_tip {V : Type u} (G : SimpleGraph V) (r : V)
    (a b : ℕ) (h : a=b) (ha : 0<a) (hb : 0<b) :
    pendantRewidthIso G r a b h (pendantTip a ha)=pendantTip b hb := by
  subst b
  rfl

def pathCompoundWidthIso (s t n : ℕ) (hs : 0<s) (h : t+s=n) :
    pendantGraph (SimpleGraph.pathGraph s) ⟨0,hs⟩ t ≃g SimpleGraph.pathGraph n := by
  subst n
  exact pathCompoundIso s t hs

 theorem pathCompoundWidthIso_tip (s t n : ℕ) (hs : 0<s) (ht : 0<t) (h : t+s=n)
    (x : Fin n) (hx : x.val=0) :
    (pathCompoundWidthIso s t n hs h).symm x=pendantTip t ht := by
  subst n
  apply (pathCompoundIso s t hs).injective
  change (pathCompoundIso s t hs).toEquiv ((pathCompoundIso s t hs).toEquiv.symm x)=_
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  exact hx.trans (pathCompoundIso_tip s t hs ht).symm

 theorem pathCompoundWidthIso_exit (s t n : ℕ) (hs : 0<s) (h : t+s=n)
    (x : Fin n) (hx : x.val+1=n) :
    (pathCompoundWidthIso s t n hs h).symm x=.inl (pathLast hs) := by
  subst n
  apply (pathCompoundIso s t hs).injective
  change (pathCompoundIso s t hs).toEquiv ((pathCompoundIso s t hs).toEquiv.symm x)=_
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have hp := pathCompoundIso_exit s t hs
  omega

end ExactPath.DecoratedSparse
