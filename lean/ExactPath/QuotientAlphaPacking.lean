import ExactPath.QuotientPacketIndexedPacking
import ExactPath.QuotientPacketBands

namespace ExactPath.QuotientPacket
open scoped BigOperators

universe u
variable {h : ℕ} {Q : SimpleGraph (Fin (h+1))} (g : GracefulLabeling Q h)
  (V : Fin (h+1) → Type u) (G : ∀ i, SimpleGraph (V i))
  {a b : Fin (h+1) → ℕ} (f : ∀ i, AlphaIndexing (G i) (a i) (b i))

/-- The center of the complementary block layout is an actual separating
rank cut for every internal packet. -/
theorem nestedRank_low_iff (x : Σ i,V i) :
    (NestedPacket.vertexRank f x).val<(∑ i,a i) ↔
      ((f x.1).vertex x.2).isLeft=true := by
  rcases x with ⟨i,x⟩
  change (NestedPacket.rank a b ⟨i,(f i).vertex x⟩).val<_ ↔ _
  have ha := NestedPacket.total_partition a i
  have hb := NestedPacket.total_partition b i
  cases hx : (f i).vertex x with
  | inl j =>
    rw [NestedPacket.rank_low]
    simp only [Sum.isLeft_inl]
    have := j.isLt
    constructor
    · intro; trivial
    · intro; omega
  | inr j =>
    rw [NestedPacket.rank_high]
    simp only [Sum.isLeft_inr,Bool.false_eq_true,iff_false]
    have := j.isLt
    omega

theorem nestedRank_cross_of_colors (x y : Σ i,V i)
    (hc : ((f x.1).vertex x.2).isLeft≠((f y.1).vertex y.2).isLeft) :
    ((NestedPacket.vertexRank f x).val<(∑ i,a i) ∧
      (∑ i,a i)≤(NestedPacket.vertexRank f y).val) ∨
    ((NestedPacket.vertexRank f y).val<(∑ i,a i) ∧
      (∑ i,a i)≤(NestedPacket.vertexRank f x).val) := by
  have hx := nestedRank_low_iff V G f x
  have hy := nestedRank_low_iff V G f y
  cases h₁ : ((f x.1).vertex x.2).isLeft <;>
    cases h₂ : ((f y.1).vertex y.2).isLeft <;>
    simp_all <;> omega

/-- Alpha upgrade of the exact graceful packing. Its sole extra geometric
condition is that each actual bridge straddles the central block cut. -/
noncomputable def indexedAlphaPacking (p : Ports Q V)
    (ports : ∀ e,
      Nat.dist (NestedPacket.vertexRank f (p.left e)).val
        (NestedPacket.vertexRank f (p.right e)).val = vacancy (a := a) (b := b) g e)
    (crossPorts : ∀ e,
      ((f (p.left e).1).vertex (p.left e).2).isLeft≠
        ((f (p.right e).1).vertex (p.right e).2).isLeft) :
    AlphaLabeling (graph Q V G p) ((∑ i,(a i+b i))-1) where
  toGracefulLabeling := indexedGracefulPacking g V G f p ports
  cut := ∑ i,a i
  cut_le := by
    have hp := NestedPacket.total_positive f
    rw [Nat.sub_add_cancel hp,Finset.sum_add_distrib]
    omega
  cross := by
    intro x y hxy
    change s(x,y)∈(graph Q V G p).edgeSet at hxy
    rw [graph_edgeSet] at hxy
    obtain ⟨e,he⟩ := hxy
    change ((NestedPacket.vertexRank f x).val<_ ∧ _≤(NestedPacket.vertexRank f y).val) ∨
      ((NestedPacket.vertexRank f y).val<_ ∧ _≤(NestedPacket.vertexRank f x).val)
    apply nestedRank_cross_of_colors V G f
    cases e with
    | inl e =>
      rcases e with ⟨i,e,heG⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        have hc := (f i).cross (show (G i).Adj u v from heG)
        change s(⟨i,u⟩,⟨i,v⟩)=s(x,y) at he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hc
        · exact hc.symm
    | inr e =>
      change s(p.left e,p.right e)=s(x,y) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact crossPorts e
      · exact (crossPorts e).symm

end ExactPath.QuotientPacket
