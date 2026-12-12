import ExactPath.DecoratedContractionGraph
import ExactPath.StarConnectorGraph

namespace ExactPath.DecoratedStub
universe u v w
variable {I : Type u} [DecidableEq I] {Q : SimpleGraph I} {root : I}
    (E : RootedEdgeEncoding Q root) (central : {i : I // i≠root})
    (hc : E.parent central.val=root)
    (V : I → Type v)
    (parentPort : ∀e : {i : I // i≠root},V (E.parent e.val))
    (childPort : ∀e : {i : I // i≠root},V e.val)

/-- The root stub lies on the chosen central connector; every other stub lies
on that component's incoming connector. -/
def stubMark (i : I) : V i :=
  if hi : i=root then (hc.trans hi.symm) ▸ parentPort central
  else childPort ⟨i,hi⟩

@[simp] theorem stubMark_nonroot (e : {i : I // i≠root}) :
    stubMark E central hc V parentPort childPort e.val=childPort e := by
  simp [stubMark,e.property]

@[simp] theorem stubMark_central :
    stubMark E central hc V parentPort childPort (E.parent central.val)=parentPort central := by
  simp [stubMark,hc]

 theorem stubMark_natural (W : I → Type w) (f : ∀i,V i → W i) (i : I) :
    stubMark E central hc W (fun e => f _ (parentPort e)) (fun e => f _ (childPort e)) i=
      f i (stubMark E central hc V parentPort childPort i) := by
  by_cases hi : i=root
  · simp only [stubMark,dif_pos hi]
    generalize hc.trans hi.symm = h
    cases h
    rfl
  · simp only [stubMark,dif_neg hi]

 theorem stubMark_inl (W : I → Type w) (i : I) :
    stubMark E central hc (fun i => V i ⊕ W i)
      (fun e => Sum.inl (parentPort e)) (fun e => Sum.inl (childPort e)) i=
      Sum.inl (stubMark E central hc V parentPort childPort i) :=
  stubMark_natural E central hc V parentPort childPort _ (fun _ => Sum.inl) i

/-- The endpoint convention includes a zero-vertex preparatory stub. -/
def childStubPort (q : I → ℕ) (e : {i : I // i≠root}) : V e.val ⊕ Fin (q e.val) :=
  pendantEnd (childPort e) (q e.val)

def parentStubPort (q : I → ℕ) (e : {i : I // i≠root}) :
    V (E.parent e.val) ⊕ Fin (q (E.parent e.val)) :=
  if e=central then pendantEnd (parentPort e) (q (E.parent e.val)) else .inl (parentPort e)

def stubPrefix (q : I → ℕ) (e : {i : I // i≠root}) : ℕ :=
  if e=central then q root else 0

end ExactPath.DecoratedStub
