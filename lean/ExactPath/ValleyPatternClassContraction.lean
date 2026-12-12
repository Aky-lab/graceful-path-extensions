import ExactPath.ValleyPatternClass
import ExactPath.ValleyPatternWeightedContraction

/-! # Uniform source-pattern closure under guarded selected-edge contraction -/
namespace ExactPath.ValleyPattern
open ComponentQuotient
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : LeafSpine G) (K : Set (Sym2 V)) (hT : G.IsTree) (hK : K ⊆ G.edgeSet)
variable [Fintype (Component G K)]
attribute [local instance] Classical.propDecidable
variable (hne : K.Nonempty)
variable (keep : ∀ v : P.toSpine.Off, s(v.val,P.toSpine.attachment G v) ∈ K →
  ∀ y, G.Adj (P.toSpine.attachment G v) y → s(P.toSpine.attachment G v,y) ∈ K)

noncomputable def LeafSpine.contract : LeafSpine (quotient G K) where
  toSpine := contractedSpine G P.toSpine K hT hK
  positive := (guarded_quotient_leaf_spine G P.toSpine K hT hK hne P.positive
    (P.left_degree G) (P.right_degree G) keep).1
  leftLeaf := by
    simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using
      (guarded_quotient_leaf_spine G P.toSpine K hT hK hne P.positive
        (P.left_degree G) (P.right_degree G) keep).2.1
  rightLeaf := by
    simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using
      (guarded_quotient_leaf_spine G P.toSpine K hT hK hne P.positive
        (P.left_degree G) (P.right_degree G) keep).2.2
  subcubic := guarded_quotient_subcubic G P.toSpine K hT hK P.positive
    (P.left_degree G) (P.right_degree G) (P.degree_bound G) keep

 theorem LeafSpine.contract_admissible (weight : Sym2 V → ℝ)
    (ha : P.Admissible G hT weight) :
    (P.contract G K hT hK hne keep).Admissible (quotient G K) (quotient_isTree G K hT hK)
      (quotientRawWeight G K hT.isAcyclic hK weight) := by
  constructor
  · exact contracted_weighted_guards G P.toSpine K hT hK weight ha.1 keep
  · exact contracted_canonical_valley G P.toSpine hT P.positive
      (P.left_degree G) (P.right_degree G) (P.degree_bound G) K hK keep
      (P.contract G K hT hK hne keep).positive
      ((P.contract G K hT hK hne keep).left_degree _)
      ((P.contract G K hT hK hne keep).right_degree _)
      ((P.contract G K hT hK hne keep).degree_bound _) weight ha.2

end ExactPath.ValleyPattern
