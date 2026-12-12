import ExactPath.StarConnectorGraph

namespace ExactPath
universe u

@[simp] theorem pendantConcatIso_end {V : Type u} (G : SimpleGraph V) (r : V)
    (q k : ℕ) (hq : 0<q) :
    pendantConcatIso G r q k hq (pendantEnd (pendantTip q hq) k) =
      pendantEnd r (q+k) := by
  cases k with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      apply congrArg Sum.inr
      apply Fin.ext
      simp [pathLast]
  | succ k => exact pendantConcatIso_tip G r q (k+1) hq (by omega)

/-- Vertices in the seed-prepared packet; all stub vertices are still present. -/
def StarStubVertex {h : ℕ} (C D : Type u) (P : Fin h → Type u)
    (l q₀ k₀ : ℕ) (q k : Fin h → ℕ) : Fin (h+1) → Type u :=
  Fin.cases (((C ⊕ Fin l) ⊕ (D ⊕ Fin q₀)) ⊕ Fin k₀)
    (fun i => (P i ⊕ Fin (q i)) ⊕ Fin (k i))

instance starStubVertexFintype {h : ℕ} (C D : Type u) (P : Fin h → Type u)
    [Fintype C] [Fintype D] [∀ i, Fintype (P i)]
    (l q₀ k₀ : ℕ) (q k : Fin h → ℕ) (i : Fin (h+1)) :
    Fintype (StarStubVertex C D P l q₀ k₀ q k i) :=
  by induction i using Fin.cases <;> dsimp [StarStubVertex] <;> infer_instance

def starStubPieces {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (s : ∀ i, P i)
    (l q₀ k₀ : ℕ) (q k : Fin h → ℕ) (hl : 0<l) (hq₀ : 0<q₀)
    (hq : ∀ i, 0<q i) : ∀ i, SimpleGraph (StarStubVertex C D P l q₀ k₀ q k i) :=
  Fin.cases
    (connectorGraph (pendantGraph G r₀ l) (pendantGraph H s₀ q₀)
      (pendantTip l hl) (pendantTip q₀ hq₀) k₀)
    (fun i => pendantGraph (pendantGraph (Q i) (s i) (q i))
      (pendantTip (q i) (hq i)) (k i))

/-- Explicit isomorphisms on each piece, before introducing any labeling. -/
def starStubPieceIso {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (s : ∀ i, P i)
    (l q₀ k₀ : ℕ) (q k : Fin h → ℕ) (hl : 0<l) (hq₀ : 0<q₀)
    (hq : ∀ i, 0<q i) : ∀ i,
    starStubPieces G H Q r₀ s₀ s l q₀ k₀ q k hl hq₀ hq i ≃g
      starConnectorPieces G H Q r₀ s₀ s (q₀+(l+k₀)) (fun i => q i+k i) i :=
  Fin.cases (connectorAbsorbStubsIso G H r₀ s₀ l q₀ k₀ hl hq₀)
    (fun i => pendantConcatIso (Q i) (s i) (q i) (k i) (hq i))

/-- Removing the last bridge from each nondistinguished connector gives exactly
`packetGraph`; absorbing the prepared seed stubs recovers the literal target.
No whole-target graph isomorphism or labeling is supplied as a hypothesis. -/
def starStubPacketIso {h : ℕ} {C D : Type u} {P : Fin h → Type u}
    (G : SimpleGraph C) (H : SimpleGraph D) (Q : ∀ i, SimpleGraph (P i))
    (r₀ : C) (s₀ : D) (r : Fin h → C) (s : ∀ i, P i)
    (l q₀ k₀ : ℕ) (q k : Fin h → ℕ) (hl : 0<l) (hq₀ : 0<q₀)
    (hq : ∀ i, 0<q i) :
    packetGraph _ (starStubPieces G H Q r₀ s₀ s l q₀ k₀ q k hl hq₀ hq)
      (fun i => .inl (.inl (.inl (r i))))
      (fun i => pendantEnd (pendantTip (q i) (hq i)) (k i)) ≃g
    starConnectorGraph G H Q r₀ s₀ r s (q₀+(l+k₀)) (fun i => q i+k i) := by
  let f := starStubPieceIso G H Q r₀ s₀ s l q₀ k₀ q k hl hq₀ hq
  have hr : (fun i : Fin h => f 0 (.inl (.inl (.inl (r i))))) =
      (fun i => .inl (.inl (r i))) := by rfl
  have hs : (fun i : Fin h => f i.succ (pendantEnd (pendantTip (q i) (hq i)) (k i))) =
      (fun i => pendantEnd (s i) (q i+k i)) := by
    funext i
    exact pendantConcatIso_end (Q i) (s i) (q i) (k i) (hq i)
  simpa only [hr, hs, starConnectorGraph] using
    (packetCongrIso f (fun i => .inl (.inl (.inl (r i))))
      (fun i => pendantEnd (pendantTip (q i) (hq i)) (k i)))

end ExactPath
