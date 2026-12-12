import ExactPath.TipGapThreeTip
import ExactPath.TipGapExtremeConstruction

namespace ExactPath.TipGap
open TreeBranchPattern

def unitArmLengths (L M : ℕ) : Fin 3 → ℕ := ![L,M,1]

def unitThirdToStar (L M : ℕ) :
    ((Fin (L+1) ⊕ Fin 1) ⊕ Fin M) → ThreeTipVertex (unitArmLengths L M)
  | .inl (.inl i) => if h : i.val = L then none
      else some ⟨0,⟨L-1-i.val,by simp only [unitArmLengths,Matrix.cons_val_zero]; omega⟩⟩
  | .inl (.inr _) => some ⟨2,⟨0,by simp [unitArmLengths]⟩⟩
  | .inr j => some ⟨1,j⟩

def unitThirdFromStar (L M : ℕ) :
    ThreeTipVertex (unitArmLengths L M) → ((Fin (L+1) ⊕ Fin 1) ⊕ Fin M)
  | none => .inl (.inl (Fin.last L))
  | some ⟨i,j⟩ =>
      if hi : i=0 then .inl (.inl ⟨L-1-j.val,by omega⟩)
      else if hj : i=1 then .inr ⟨j.val,by simpa [unitArmLengths,hj] using j.isLt⟩
      else .inl (.inr 0)

def unitThirdEquiv (L M : ℕ) :
    ((Fin (L+1) ⊕ Fin 1) ⊕ Fin M) ≃ ThreeTipVertex (unitArmLengths L M) where
  toFun := unitThirdToStar L M
  invFun := unitThirdFromStar L M
  left_inv := by
    rintro ((i | i) | j)
    · dsimp [unitThirdToStar]
      split_ifs with h
      · simp only [unitThirdFromStar]
        congr 2
        exact Fin.ext (by simp [h])
      · simp only [unitThirdFromStar, dite_true]
        congr 2
        apply Fin.ext
        dsimp
        have := i.isLt
        omega
    · fin_cases i
      rfl
    · rfl
  right_inv := by
    rintro (_ | ⟨i,j⟩)
    · simp [unitThirdFromStar,unitThirdToStar]
    · fin_cases i
      · have hj : j.val < L := j.isLt
        change unitThirdToStar L M (.inl (.inl ⟨L-1-j.val,by omega⟩)) = some ⟨0,j⟩
        rw [unitThirdToStar, dif_neg (show L-1-j.val ≠ L by omega)]
        apply congrArg some
        apply congrArg (Sigma.mk 0)
        apply Fin.ext
        dsimp
        omega
      · rfl
      · fin_cases j
        rfl

/-- The positive construction is the literal three-leg spider, not merely an
unrelated alpha tree of the same order. -/
def unitThirdIso (L M : ℕ) (hM : 0 < M) :
    unitThirdGraph L M hM ≃g starPathGraph (unitArmLengths L M) where
  toEquiv := unitThirdEquiv L M
  map_rel_iff' := by
    rintro ((x | x) | x) ((y | y) | y)
    all_goals have hx := x.isLt
    all_goals have hy := y.isLt
    all_goals dsimp only [unitThirdEquiv, Equiv.coe_fn_mk]
    all_goals simp only [unitThirdGraph, bridgeGraph_adj_inl, bridgeGraph_adj_inr,
      bridgeGraph_adj_cross, bridgeGraph_adj_cross', unitThirdToStar]
    all_goals (try split_ifs) <;>
      simp_all [starPathGraph, SimpleGraph.pathGraph_adj, Fin.ext_iff, pathFirst] <;>
      omega

/-- Transport of the complete class-index data along a graph isomorphism. -/
def pullbackIndexing {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a b : ℕ} (iso : G ≃g H) (f : AlphaIndexing H a b) : AlphaIndexing G a b where
  nonempty := f.nonempty
  vertex := iso.toEquiv.trans f.vertex
  colors := iso.mapEdgeSet.trans f.colors
  cross := by intro x y h; exact f.cross (iso.map_rel_iff.mpr h)
  edge_sum e := by
    have h := f.edge_sum (iso.mapEdgeSet e)
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ x y => exact h

theorem unitThirdIso_first (L M : ℕ) (hL : 0 < L) (hM : 0 < M) :
    unitThirdIso L M hM (.inl (.inl 0)) = tipRay (unitArmLengths L M) 0 0 := by
  change unitThirdToStar L M (.inl (.inl 0)) = _
  simp [unitThirdToStar, tipRay, unitArmLengths, hL, ne_of_lt hL]

theorem unitThirdIso_last (L M : ℕ) (hM : 0 < M) :
    unitThirdIso L M hM (.inr (pathLast hM)) = tipRay (unitArmLengths L M) 1 0 := by
  change unitThirdToStar L M (.inr (pathLast hM)) = _
  simp [unitThirdToStar, tipRay, unitArmLengths, pathLast, hM]

theorem unit_spider_has_extreme_ports (L M : ℕ) (hL : 0 < L) (hM : 0 < M) :
    ∃ A B, ∃ F : AlphaIndexing (starPathGraph (unitArmLengths L M)) A B,
      classIndex (F.vertex (tipRay (unitArmLengths L M) 0 0)) = 0 ∧
      classDeficit (F.vertex (tipRay (unitArmLengths L M) 1 0)) = 0 := by
  obtain ⟨a,b,f,hfirst,hlast⟩ := unit_third_extreme_labeling L M hM
  refine ⟨a,b,pullbackIndexing (unitThirdIso L M hM).symm f,?_,?_⟩
  · rw [← unitThirdIso_first L M hL hM]
    simpa [pullbackIndexing] using hfirst
  · rw [← unitThirdIso_last L M hM]
    simpa [pullbackIndexing] using hlast

/-- Full R4: two designated tips can simultaneously have index zero and
zero deficit exactly when the third arm is a unit edge. The two marked arm
lengths are arbitrary positive naturals, and all initial alpha orders are covered. -/
theorem three_tip_extreme_iff_unit (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i) :
    (∃ A B, ∃ f : AlphaIndexing (starPathGraph n) A B,
      classIndex (f.vertex (tipRay n 0 0)) = 0 ∧
      classDeficit (f.vertex (tipRay n 1 0)) = 0) ↔ n 2 = 1 := by
  constructor
  · rintro ⟨a,b,f,hfirst,hlast⟩
    exact three_tip_extreme_requires_unit n hn f hfirst hlast
  · intro h
    have heq : n = unitArmLengths (n 0) (n 1) := by
      funext i
      fin_cases i <;> simp [unitArmLengths,h]
    have hh := unit_spider_has_extreme_ports (n 0) (n 1) (hn 0) (hn 1)
    rw [← heq] at hh
    exact hh

end ExactPath.TipGap
