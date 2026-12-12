import ExactPath.SixArmShortCone
import ExactPath.SixArmLongComponent
import ExactPath.SpiderEvenTriple

namespace ExactPath

/-- Even central and odd internal marks are both in the even-order theorem. -/
example : ∃ f : AlphaLabeling (SimpleGraph.pathGraph 12) 11,
    f.cut=6 ∧ (f.label (5 : Fin 12)).val=0 := PathZero.even 6 5

/-- The all-equal six-width case lies in the strict cone, including its boundary
at the minimal width one. It is not dependent on the unequal-arm helper. -/
example (a : ℕ) (ha : 0<a) :
    (SixArmShortCone.graph (fun _ => a) (fun _ _ _ => le_rfl) ha).IsTree ∧
      Graceful (SixArmShortCone.graph (fun _ => a) (fun _ _ _ => le_rfl) ha) :=
  SixArmShortCone.graceful_tree _ _ ha (by omega)

/-- The long alpha component allows equality at the cone boundary. -/
example (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    ∃ f : AlphaLabeling (SixArm.longComponent a b (a+b) ha hb (by omega))
      (2*(a+b)-1+(2*(a+b)-1)+1),
      f.cut=a+b+(a+b) ∧ (f.label (SixArm.longHub a b (a+b) ha hb)).val=0 :=
  SixArm.longComponent_alpha_zero a b (a+b) ha hb le_rfl

#print axioms PathZero.even
#print axioms PathZero.odd_unequal_even_arms
#print axioms SpiderLongArm.exists_even_attachment
#print axioms SpiderEvenTriple.graceful_zero
#print axioms SixArm.longComponent_alpha_zero
#print axioms SixArmShortCone.graceful_zero_standard
#print axioms SixArmShortCone.graceful_tree

end ExactPath
