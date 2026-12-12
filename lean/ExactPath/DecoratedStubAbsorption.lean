import ExactPath.DecoratedStubInternal
import ExactPath.DecoratedStubCross

namespace ExactPath.DecoratedStub
open DecoratedContraction
universe u v
private theorem reverse_adj_iff {A : Type u} {B : Type v} {G : SimpleGraph A} {H : SimpleGraph B}
    {a b : A} {c d : B} (h : G.Adj a b ↔ H.Adj c d) : G.Adj b a ↔ H.Adj d c :=
  ⟨fun hh => H.symm (h.mp (G.symm hh)),fun hh => G.symm (h.mpr (H.symm hh))⟩

variable {I : Type u} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i≠root})
    (hc : E.parent central.val=root) (V : I → Type v) (G : ∀i,SimpleGraph (V i))
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)
    (q : I → ℕ) (length : {i : I // i≠root} → ℕ) (positive : ∀e,0<length e)

include positive in
/-- Preparatory seed stubs are exactly the corresponding initial and final
segments of the requested original connectors, including zero-length stubs. -/
def absorptionIso : source E central hc V G parentPort childPort q length ≃g
    graph E V G parentPort childPort (total central q length) where
  toEquiv := vertexEquiv central V q length
  map_rel_iff' := by
    intro x y
    rcases x with ⟨i,a|a⟩ | ⟨e,a⟩ <;> rcases y with ⟨j,b|b⟩ | ⟨f,b⟩
    · exact (source_old_old E central hc V G parentPort childPort q length positive i j a b).symm
    · exact (mapped_old_stub E central hc V G parentPort childPort q length positive i j a b).trans
        (source_old_stub E central hc V G parentPort childPort q length positive i j a b).symm
    · exact mapped_old_middle E central hc V G parentPort childPort q length i a f b
    · exact reverse_adj_iff ((mapped_old_stub E central hc V G parentPort childPort q length positive j i b a).trans
        (source_old_stub E central hc V G parentPort childPort q length positive j i b a).symm)
    · exact (mapped_stub_stub E central V G parentPort childPort q length positive i j a b).trans
        (source_stub_stub E central hc V G parentPort childPort q length positive i j a b).symm
    · exact mapped_stub_middle E central hc V G parentPort childPort q length i a f b
    · exact reverse_adj_iff (mapped_old_middle E central hc V G parentPort childPort q length j b e a)
    · exact reverse_adj_iff (mapped_stub_middle E central hc V G parentPort childPort q length j b e a)
    · exact mapped_middle_middle E central hc V G parentPort childPort q length e f a b

@[simp] theorem absorptionIso_old (i : I) (x : V i) :
    absorptionIso E central hc V G parentPort childPort q length positive (.inl ⟨i,.inl x⟩)=.inl ⟨i,x⟩ := rfl

end ExactPath.DecoratedStub
