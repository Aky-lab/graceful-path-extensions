import ExactPath.TipGapBase

namespace ExactPath.TipGap

theorem distance_nine_endpoints {x y : Fin 10} (h : Nat.dist x.val y.val = 9) :
    (x=0 ∧ y=9) ∨ (x=9 ∧ y=0) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [Nat.dist] at h
  by_cases hxy : x.val ≤ y.val
  · left
    constructor <;> apply Fin.ext <;> omega
  · right
    constructor <;> apply Fin.ext <;> omega


end ExactPath.TipGap
