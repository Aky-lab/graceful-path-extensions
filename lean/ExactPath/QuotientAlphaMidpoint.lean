import ExactPath.QuotientAlphaPacking

namespace ExactPath.QuotientPacket
open scoped BigOperators

/-- A balanced alpha quotient puts equal-bit bridge blocks on opposite sides
of the central physical cut. -/
theorem balanced_quotient_colors {h : ℕ} {Q : SimpleGraph (Fin (h+1))}
    (g : AlphaLabeling Q h) (hmid : 2*g.cut=h+1)
    (hdepth : ∀ i,depth g.toGracefulLabeling i=i)
    {i j : Fin (h+1)} (hij : Q.Adj i j) (bit : Bool) :
    lowForBit i bit≠lowForBit j bit := by
  intro he
  have hi := blockAt_lowForBit g.toGracefulLabeling hdepth i bit
  have hj := blockAt_lowForBit g.toGracefulLabeling hdepth j bit
  have hc := g.cross hij
  have hvi := (g.label i).isLt
  have hvj := (g.label j).isLt
  have hii := i.isLt
  have hjj := j.isLt
  rw [← he] at hj
  cases hh : lowForBit i bit <;> cases bit <;>
    simp only [hh,blockAt,Bool.false_eq_true,if_false,if_true,evenBlock,oddBlock] at hi hj
  all_goals rcases hc with hc|hc <;> omega

universe u
variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} (g : AlphaLabeling Q h)
  (V : Fin (h+1) → Type u) (G : ∀ i,SimpleGraph (V i))
  {a b : Fin (h+1) → ℕ} (f : ∀ i,AlphaIndexing (G i) (a i) (b i))

/-- Midpoint-cut alpha transfer for the actual complementary-block packing.
The bit condition is the one constructed by rooted path/compound propagation. -/
noncomputable def balancedIndexedAlphaPacking
    (hmid : 2*g.cut=h+1) (hdepth : ∀ i,depth g.toGracefulLabeling i=i)
    (p : Ports Q V)
    (ports : ∀ e,
      Nat.dist (NestedPacket.vertexRank f (p.left e)).val
        (NestedPacket.vertexRank f (p.right e)).val =
          vacancy (a := a) (b := b) g.toGracefulLabeling e)
    (sameBit : ∀ e,∃ bit : Bool,
      ((f (p.left e).1).vertex (p.left e).2).isLeft=lowForBit (p.left e).1 bit ∧
      ((f (p.right e).1).vertex (p.right e).2).isLeft=lowForBit (p.right e).1 bit) :
    AlphaLabeling (graph Q V G p) ((∑ i,(a i+b i))-1) :=
  indexedAlphaPacking g.toGracefulLabeling V G f p ports (by
    intro e
    obtain ⟨bit,hl,hr⟩ := sameBit e
    rw [hl,hr]
    apply balanced_quotient_colors g hmid hdepth
    change s((p.left e).1,(p.right e).1)∈Q.edgeSet
    rw [p.endpoints]
    exact e.property)

end ExactPath.QuotientPacket
