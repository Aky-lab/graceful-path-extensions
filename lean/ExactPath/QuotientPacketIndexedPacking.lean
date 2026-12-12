import ExactPath.QuotientPacketPacking

namespace ExactPath.QuotientPacket
open scoped BigOperators

universe u
variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} (g : GracefulLabeling Q h)
  (V : Fin (h+1) → Type u) (G : ∀ i, SimpleGraph (V i))
  {a b : Fin (h+1) → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i))

/-- Indexed form for components already arranged in their physical depths. -/
noncomputable def indexedPalette : Edge Q V G ≃ Fin ((∑ i, (a i+b i))-1) :=
  ((Equiv.sigmaCongrRight fun i => (f i).toAlphaLabeling.colors).sumCongr
    (vacancyAssignment g)).trans
    (NestedPacketPalette.paletteEquiv (fun i => a i+b i) (fun i => (f i).nonempty))

noncomputable def indexedGracefulPacking (p : Ports Q V)
    (ports : ∀ e,
      Nat.dist (NestedPacket.vertexRank f (p.left e)).val
        (NestedPacket.vertexRank f (p.right e)).val = vacancy (a := a) (b := b) g e) :
    GracefulLabeling (graph Q V G p) ((∑ i, (a i+b i))-1) :=
  gracefulLabeling Q V G p (NestedPacket.labelingRank f) (indexedPalette g V G f)
    (by
      intro i e
      exact NestedPacket.internal_length f i e)
    (by
      intro e
      change Nat.dist (NestedPacket.vertexRank f (p.left e)).val
        (NestedPacket.vertexRank f (p.right e)).val =
          vacancy (a := a) (b := b) g e-1+1
      rw [ports]
      exact (Nat.sub_add_cancel (NestedPacketPalette.inner_positive _
        (fun i => (f i).nonempty) (vacancyCut g e))).symm)

end ExactPath.QuotientPacket
