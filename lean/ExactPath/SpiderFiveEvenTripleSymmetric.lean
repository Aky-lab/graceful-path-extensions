import ExactPath.SpiderFiveEvenTripleTransport

namespace ExactPath.SpiderFive.EvenTripleCanonical
set_option linter.unusedSimpArgs false

/-- Reverse exactly the two peripheral paths whose centered construction
uses their last endpoint. The underlying singleton hub stays fixed. -/
def symmetricPieces (t : ℕ) : (i : Fin 4) →
    SpiderCanonical.pieces (order (fun _ => t)) i ≃g SpiderEvenSymmetric.pieces t i
  | ⟨0,_⟩ => SimpleGraph.Iso.refl
  | ⟨1,_⟩ => PathZero.reversal (2*t)
  | ⟨2,_⟩ => SimpleGraph.Iso.refl
  | ⟨3,_⟩ => PathZero.reversal (2*t)

theorem symmetric_roots (t : ℕ) (ht : 0<t) :
    (fun i => symmetricPieces t 0 (SpiderCanonical.roots
      (order (fun _ => t)) (order_pos _ (fun _ => ht)) i))=SpiderEvenSymmetric.roots t := by
  funext i
  apply Fin.ext
  rfl

theorem symmetric_ports (t : ℕ) (ht : 0<t) :
    (fun i => symmetricPieces t i.succ (SpiderCanonical.ports
      (order (fun _ => t)) (order_pos _ (fun _ => ht)) i))=SpiderEvenSymmetric.ports t ht := by
  funext i
  fin_cases i <;> apply Fin.ext <;> rfl

noncomputable def symmetricIso (t : ℕ) (ht : 0<t) :
    graph (fun _ => t) (fun _ => ht) ≃g SpiderEvenSymmetric.graph t ht where
  toEquiv := Equiv.sigmaCongrRight (fun i => (symmetricPieces t i).toEquiv)
  map_rel_iff' := by
    intro x y
    let E := packetCongrIso (symmetricPieces t)
      (SpiderCanonical.roots (order (fun _ => t)) (order_pos _ (fun _ => ht)))
      (SpiderCanonical.ports (order (fun _ => t)) (order_pos _ (fun _ => ht)))
    have hh := E.map_rel_iff (a:=x) (b:=y)
    change (packetGraph (SpiderEvenSymmetric.Vertex t) (SpiderEvenSymmetric.pieces t)
      (fun i => symmetricPieces t 0 (SpiderCanonical.roots
        (order (fun _ => t)) (order_pos _ (fun _ => ht)) i))
      (fun i => symmetricPieces t i.succ (SpiderCanonical.ports
        (order (fun _ => t)) (order_pos _ (fun _ => ht)) i))).Adj
      ((Equiv.sigmaCongrRight (fun i => (symmetricPieces t i).toEquiv)) x)
      ((Equiv.sigmaCongrRight (fun i => (symmetricPieces t i).toEquiv)) y) ↔ _ at hh
    rw [symmetric_roots t ht,symmetric_ports t ht] at hh
    exact hh

@[simp] theorem symmetricIso_hub (t : ℕ) (ht : 0<t) :
    symmetricIso t ht (hub (fun _ => t) (fun _ => ht))=SpiderEvenSymmetric.hub t := rfl

end ExactPath.SpiderFive.EvenTripleCanonical
