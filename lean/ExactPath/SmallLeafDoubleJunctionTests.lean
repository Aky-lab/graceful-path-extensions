import ExactPath.SmallLeafDoubleJunction

namespace ExactPath.SmallLeafDoubleJunctionTests

open SmallLeafDoubleJunction

example : ∃ F : AlphaLabeling (graph 2 2 2 2 (by decide) (by decide)
    (by decide) (by decide) false false 0) 17, F.cut=9 := by
  obtain ⟨F,hF⟩ := balanced_alpha 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
    false false 0
  refine ⟨F,?_⟩
  dsimp [order,internal] at hF
  omega

example : ∃ F : AlphaLabeling (graph 2 2 2 2 (by decide) (by decide)
    (by decide) (by decide) true true 0) 15, F.cut=8 := by
  obtain ⟨F,hF⟩ := balanced_alpha 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
    true true 0
  refine ⟨F,?_⟩
  dsimp [order,internal] at hF
  omega

example : ∃ F : AlphaLabeling (graph 2 2 2 2 (by decide) (by decide)
    (by decide) (by decide) true false 0) 17, F.cut=9 := by
  obtain ⟨F,hF⟩ := balanced_alpha 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
    true false 0
  refine ⟨F,?_⟩
  dsimp [order,internal] at hF
  omega

example : ∃ F : AlphaLabeling (graph 2 2 2 2 (by decide) (by decide)
    (by decide) (by decide) false true 0) 17, F.cut=9 := by
  obtain ⟨F,hF⟩ := balanced_alpha 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
    false true 0
  refine ⟨F,?_⟩
  dsimp [order,internal] at hF
  omega

#print axioms SmallLeafZeroTail.alpha_tail_cut
#print axioms SmallLeafZeroConnector.alpha_connector_cut
#print axioms SmallLeafDoubleJunction.balanced_alpha
#print axioms SmallLeafDoubleJunction.isTree

end ExactPath.SmallLeafDoubleJunctionTests
