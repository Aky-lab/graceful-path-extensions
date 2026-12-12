import ExactPath.FourLeafPatternStubSource

/-! # Identity-preserving transport between equal major connector lengths -/
namespace ExactPath.FourLeafPattern
universe u v
variable {I : Type u} {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (V : I → Type v) (G : ∀ i,SimpleGraph (V i))
    (parentPort : ∀ e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀ e : {i : I // i≠root},V e.val)
    (length length' : {i : I // i≠root} → ℕ) (heq : length=length')

def decoratedCountIso :
    DecoratedContraction.graph E V G parentPort childPort length ≃g
      DecoratedContraction.graph E V G parentPort childPort length' := by
  subst length'
  exact SimpleGraph.Iso.refl

@[simp] theorem decoratedCountIso_old (i : I) (x : V i) :
    decoratedCountIso E V G parentPort childPort length length' heq (.inl ⟨i,x⟩)=.inl ⟨i,x⟩ := by
  subst length'
  rfl

end ExactPath.FourLeafPattern
