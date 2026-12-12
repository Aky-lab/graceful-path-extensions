import ExactPath.ValleyActualEdgeWeights
import ExactPath.ValleyActualQuotientNumerical
import ExactPath.ValleyTrunkEdgeBounds

namespace ExactPath.ValleyPattern
open WeightedSpine
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hG : G.IsTree) (hn : 0<P.walk.length)
  (hl : G.degree P.left=1) (hr : G.degree P.right=1)

/-- One unit of approximation error, and the single central-edge loss, give
three units of physical guard slack at every actual source junction. -/
theorem approximated_coordinate_guards
    (weight : Sym2 V → ℝ) (hg : P.Guards G weight)
    (D : ℕ) (k : {v : V // v≠actualRoot G P hG} → ℕ)
    (herr : ∀e, |(D:ℝ)*weight ((actualEncoding G P hG).edge e).val-k e|≤1) :
    ∀a : P.Off,
      armLength G P hG (quotientLengths G P hG hn k) a≤
        spineLength G P hG (quotientLengths G P hG hn k)
          (armLeftEdge G P hG hn hl hr a)+3 ∧
      armLength G P hG (quotientLengths G P hG hn k) a≤
        spineLength G P hG (quotientLengths G P hG hn k)
          (armRightEdge G P hG hn hl hr a)+3 := by
  intro a
  have ha := attachmentIndex_interior G P hG hn hl hr a
  have hguard := coordinate_guards G P hG weight hg a ha.1 ha.2
  have herror := herr (actualEdges G P hG (.inr a))
  rw [actualEdge_arm] at herror
  have hleft := approximated_half_guard D 1
    (k (actualEdges G P hG (.inr a)))
    (k (actualEdges G P hG (.inl (armLeftEdge G P hG hn hl hr a))))
    _ _ hguard.1 (by simpa using herror) (by simpa using herr (actualEdges G P hG (.inl (armLeftEdge G P hG hn hl hr a))))
  have hright := approximated_half_guard D 1
    (k (actualEdges G P hG (.inr a)))
    (k (actualEdges G P hG (.inl (armRightEdge G P hG hn hl hr a))))
    _ _ hguard.2 (by simpa using herror) (by simpa [armRightEdge] using herr (actualEdges G P hG (.inl (armRightEdge G P hG hn hl hr a))))
  rw [quotient_arm_length,quotient_spine_length,quotient_spine_length]
  constructor <;> split_ifs <;> omega

/-- The exact actual arm half-widths, in their geometric source order, use
the same approximation counts as all other groups. -/
theorem approximated_arm_halves
    (weight : Sym2 V → ℝ) (hp : ∀a : P.Off,0<weight s(a.val,P.attachment G a))
    (D : ℕ) (k : {v : V // v≠actualRoot G P hG} → ℕ)
    (heven : ∀e,k e%2=0)
    (herr : ∀e, |(D:ℝ)*weight ((actualEncoding G P hG).edge e).val-k e|≤1)
    (arms : List P.Off) :
    List.Forall₂ (fun (a : ℝ) (q : ℕ)=>0≤a ∧ |(D:ℝ)*a-q|≤1)
      (arms.map (fun a=>weight s(a.val,P.attachment G a)/2))
      (arms.map (fun a=>armLength G P hG (quotientLengths G P hG hn k) a/2)) := by
  induction arms with
  | nil => exact .nil
  | cons a as ih =>
    apply List.Forall₂.cons _ ih
    refine ⟨le_of_lt (div_pos (hp a) (by norm_num)),?_⟩
    dsimp only
    rw [quotient_arm_length]
    have he := herr (actualEdges G P hG (.inr a))
    rw [actualEdge_arm] at he
    exact even_half_approximation D _ _ (heven _) he

end ExactPath.ValleyPattern
