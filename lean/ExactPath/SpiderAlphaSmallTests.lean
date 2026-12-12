import ExactPath.SpiderAlphaSmallThree
import ExactPath.SpiderAlphaSmallFour

namespace ExactPath.SpiderAlphaSmallTests
open SpiderAlphaSmall
open scoped BigOperators

/-- The smallest positive three-leg parity spider is included. -/
example : ∃ f : AlphaLabeling
    (SpiderCanonical.graph (fun _ : Fin 3 => 2) (by decide)) 5, f.cut=3 := by
  simpa [Fin.sum_univ_succ] using three_canonical_alpha (fun _ => 1) (by decide)

/-- Equal minimal half-widths require the nontrivial centered odd-path order. -/
example : ∃ f : AlphaLabeling
    (SpiderCanonical.graph (fun _ : Fin 4 => 4) (by decide)) 15, f.cut=8 := by
  simpa [Fin.sum_univ_succ] using four_canonical_alpha (fun _ => 2) (by decide)

/-- The six-piece lower threshold of the asymptotic quotient is covered. -/
example : ∃ f : AlphaLabeling
    (SpiderCanonical.graph (fun _ : Fin 4 => 6) (by decide)) 23, f.cut=12 := by
  simpa [Fin.sum_univ_succ] using four_canonical_alpha (fun _ => 3) (by decide)

/-- The odd leg can be longest, and the remaining legs need not be sorted. -/
example : ∃ f : AlphaLabeling
    (SpiderCanonical.graph ![14,4,12,6] (by decide)) 35, f.cut=18 := by
  have h := four_canonical_alpha ![7,2,6,3] (by decide)
  have hs : (∑ i : Fin 4, (![7,2,6,3] : Fin 4 → ℕ) i)=18 := by decide
  have he : (fun i : Fin 4 => 2*(![7,2,6,3] : Fin 4 → ℕ) i)=![14,4,12,6] := by
    funext i; fin_cases i <;> rfl
  rw [hs] at h
  obtain ⟨f,hf⟩ := h
  refine ⟨f.pullback (SpiderCanonical.castIso _ _ (by decide) _ ?_),hf⟩
  intro i
  exact (congrFun he i).symm

/-- The unordered three-arm version likewise has the exact balanced cut. -/
example : ∃ f : AlphaLabeling
    (SpiderCanonical.graph ![18,6,4] (by decide)) 27, f.cut=14 := by
  have h := three_canonical_alpha ![9,3,2] (by decide)
  have hs : (∑ i : Fin 3, (![9,3,2] : Fin 3 → ℕ) i)=14 := by decide
  have he : (fun i : Fin 3 => 2*(![9,3,2] : Fin 3 → ℕ) i)=![18,6,4] := by
    funext i; fin_cases i <;> rfl
  rw [hs] at h
  obtain ⟨f,hf⟩ := h
  refine ⟨f.pullback (SpiderCanonical.castIso _ _ (by decide) _ ?_),hf⟩
  intro i
  exact (congrFun he i).symm

#print axioms SpiderAmalgamation.alphaLabeling
#print axioms SpiderAmalgamation.zeroAlphaLabeling
#print axioms three_canonical_alpha
#print axioms four_canonical_alpha
#print axioms three_canonical_balanced
#print axioms four_canonical_balanced
#print axioms three_canonical_alpha_tree
#print axioms four_canonical_alpha_tree

end ExactPath.SpiderAlphaSmallTests
