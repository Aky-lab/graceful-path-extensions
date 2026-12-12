import ExactPath.DecoratedContractionMixed
import ExactPath.DecoratedContractionTheorem

namespace ExactPath.DecoratedContraction
variable {I : Type} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (length : {i : I // i≠root} → ℕ)
    (positive : ∀e,0<length e) (central : {i : I // i≠root}) (hc : E.parent central.val=root)
    (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (V : I → Type) (G : ∀i,SimpleGraph (V i)) (m : I → ℕ)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)
    (width : ∀e,Fin (k e) → ℕ)
    (hwidth : ∀e j,seedExcess central k (fun i => m i+1) e j<width e j)
    (hsum : ∀e,(∑j,width e j)=length e+(m e.val+1)+(if e=central then m root+1 else 0))

/-- Final exact graph reconstruction using the original decorated group totals.
All terminal compounds, ordinary paths, bridge endpoints, singleton widths,
and the source graph isomorphism are constructed internally. -/
noncomputable def exactDecoratedReassembleIso :=
  mixedReassembleIso E length positive central hc k hk
    (spineWidths central k (fun i => m i+1) width)
    (spineWidths_positive central k (fun i => m i+1) width hwidth)
    (normalized_group_sum E length central k hk m width hwidth hsum)
    V G parentPort childPort

end ExactPath.DecoratedContraction
