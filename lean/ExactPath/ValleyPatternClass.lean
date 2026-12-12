import ExactPath.ValleyPatternMinorClosure

/-! # Actual leaf-to-leaf subcubic source spines and their length restrictions -/
namespace ExactPath.ValleyPattern
universe u

/-- Only original geometric hypotheses: an actual simple spine with single
pendants, actual leaf endpoints, and the actual degree bound. -/
structure LeafSpine {V : Type u} (G : SimpleGraph V) extends Spine G where
  positive : 0 < toSpine.walk.length
  leftLeaf : Nat.card (G.neighborSet toSpine.left) = 1
  rightLeaf : Nat.card (G.neighborSet toSpine.right) = 1
  subcubic : ∀ x, Nat.card (G.neighborSet x) ≤ 3

namespace LeafSpine
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : LeafSpine G)

 theorem left_degree : G.degree P.left = 1 := by
  simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using P.leftLeaf

 theorem right_degree : G.degree P.right = 1 := by
  simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using P.rightLeaf

include P in
 theorem degree_bound (x : V) : G.degree x ≤ 3 := by
  simpa only [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree] using (P.subcubic x)

noncomputable def armList (hT : G.IsTree) : List P.toSpine.Off :=
  canonicalArms G P.toSpine hT P.positive (P.left_degree G) (P.right_degree G) (P.degree_bound G)

/-- The two exact source length restrictions, read in the unique canonical
order of actual side-arm attachment sites. -/
def Admissible (hT : G.IsTree) (weight : Sym2 V → ℝ) : Prop :=
  P.toSpine.Guards G weight ∧ RealValleyList ((P.armList G hT).map
    (fun v => weight s(v.val,P.toSpine.attachment G v)))

end LeafSpine
end ExactPath.ValleyPattern
