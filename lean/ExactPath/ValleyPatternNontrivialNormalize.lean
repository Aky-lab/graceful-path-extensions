import ExactPath.ValleyPatternExtendedArms

/-! # Leaf-to-leaf normalization also covers a collapsed displayed spine -/
namespace ExactPath.ValleyPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G)

/-- Every nontrivial tree with a displayed single-pendant spine has an actual
leaf-to-leaf spine extending it, even when the displayed spine is a point. -/
theorem exists_leaf_spine_of_edge (hT : G.IsTree) (edge : ∃ a b, G.Adj a b) :
    ∃ R : Spine G, G.degree R.left = 1 ∧ G.degree R.right = 1 ∧
      0 < R.walk.length ∧ PendantsInherited G P R ∧ P.walk.support.Sublist R.walk.support := by
  classical
  by_cases hp : 0 < P.walk.length
  · exact exists_leaf_spine G P hT hp
  · have hex : ∃ v : P.Off, P.attachment G v = P.left := by
      by_contra hn
      push Not at hn
      exact hp (spine_positive_of_edge G P edge hn)
    obtain ⟨v,hv⟩ := hex
    let Q := extendLeft G P v hv
    have hQ : 0 < Q.walk.length := by simp [Q,extendLeft]
    obtain ⟨R,hl,hr,hpos,hQR,hsub⟩ := exists_leaf_spine G Q hT hQ
    refine ⟨R,hl,hr,hpos,?_,?_⟩
    · exact pendantsInherited_trans G P (extendLeft_pendant_inherited G P v hv) hQR
    · exact ((List.Sublist.refl _).cons v.val).trans hsub

/-- Normalization retains the original local length inequalities. -/
theorem exists_guarded_leaf_spine_of_edge (hT : G.IsTree) (edge : ∃ a b, G.Adj a b)
    (weight : Sym2 V → ℝ) (hg : P.Guards G weight) :
    ∃ R : Spine G, G.degree R.left = 1 ∧ G.degree R.right = 1 ∧
      0 < R.walk.length ∧ P.walk.support.Sublist R.walk.support ∧ R.Guards G weight := by
  obtain ⟨R,hl,hr,hpos,_,hsub⟩ := exists_leaf_spine_of_edge G P hT edge
  exact ⟨R,hl,hr,hpos,hsub,extended_weighted_guards G P R hsub weight hg⟩

end ExactPath.ValleyPattern
