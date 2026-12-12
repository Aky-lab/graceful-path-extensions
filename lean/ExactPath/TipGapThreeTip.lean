import ExactPath.TipGapExtremeRays
import ExactPath.TreeBranchPatternStarIso

/-! R4 on the actual three-leg spider, with arbitrary positive arm lengths. -/
namespace ExactPath.TipGap
open TreeBranchPattern

abbrev ThreeTipVertex (n : Fin 3 → ℕ) := Option (Σ i, Fin (n i))

/-- Walk from the named tip of an arm back to the hub; remain at the hub after
its exact arm length. -/
def tipRay (n : Fin 3 → ℕ) (arm : Fin 3) (i : ℕ) : ThreeTipVertex n :=
  if hi : i < n arm then some ⟨arm,⟨n arm-1-i,by omega⟩⟩ else none

@[simp] theorem tipRay_end (n : Fin 3 → ℕ) (arm : Fin 3) :
    tipRay n arm (n arm) = none := by simp [tipRay]

theorem tipRay_bare (n : Fin 3 → ℕ) (arm : Fin 3) :
    BareRay (starPathGraph n) (tipRay n arm) (n arm) := by
  intro i hi v hadj
  simp only [tipRay, dif_pos hi] at hadj
  cases v with
  | none =>
    change n arm-1-i = 0 at hadj
    left
    simp [tipRay, show ¬i+1<n arm by omega]
  | some v =>
    rcases v with ⟨j,v⟩
    change ∃ h : arm=j, (SimpleGraph.pathGraph (n arm)).Adj
      ⟨n arm-1-i,by omega⟩ (h.symm ▸ v) at hadj
    obtain ⟨h,hpath⟩ := hadj
    cases h
    rcases SimpleGraph.pathGraph_adj.mp hpath with hnext | hprev
    · change n arm-1-i+1 = v.val at hnext
      right
      refine ⟨by have := v.isLt; omega, ?_⟩
      rw [tipRay, dif_pos (show i-1<n arm by omega)]
      apply congrArg some
      apply congrArg (Sigma.mk arm)
      apply Fin.ext
      dsimp at hnext ⊢
      omega
    · change v.val+1 = n arm-1-i at hprev
      left
      have hin : i+1 < n arm := by omega
      rw [tipRay, dif_pos hin]
      apply congrArg some
      apply congrArg (Sigma.mk arm)
      apply Fin.ext
      dsimp at hprev ⊢
      omega

theorem different_arm_outside (n : Fin 3 → ℕ) (arm other : Fin 3)
    (hne : other ≠ arm) (v : Fin (n other)) (i : ℕ) :
    (some ⟨other,v⟩ : ThreeTipVertex n) ≠ tipRay n arm i := by
  unfold tipRay
  split
  · intro h
    exact hne (congrArg Sigma.fst (Option.some.inj h))
  · simp

/-- R4's obstruction covers every alpha indexing of the actual three-leg
spider, for all positive marked lengths and every third length at least two. -/
theorem three_tip_extreme_obstruction (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i)
    {a b : ℕ} (f : AlphaIndexing (starPathGraph n) a b)
    (third : 2 ≤ n 2)
    (first : classIndex (f.vertex (tipRay n 0 0)) = 0)
    (last : classDeficit (f.vertex (tipRay n 1 0)) = 0) : False := by
  have hcard := Fintype.card_congr f.vertex
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_sum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hcard
  norm_num at hcard
  let u : ThreeTipVertex n := some ⟨2,⟨0,by have := hn 2; omega⟩⟩
  let v : ThreeTipVertex n := some ⟨2,⟨1,by omega⟩⟩
  have hu : (starPathGraph n).Adj none u := rfl
  have huv : (starPathGraph n).Adj u v := ⟨rfl, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
  have same : (f.vertex v).isLeft = (f.vertex none).isLeft := by
    have h1 := f.cross hu
    have h2 := f.cross huv
    cases hv : (f.vertex v).isLeft <;> cases hh : (f.vertex none).isLeft <;>
      cases huc : (f.vertex u).isLeft <;> simp_all
  apply two_extreme_rays_obstruction f (tipRay n 0) (tipRay n 1) (n 0) (n 1)
    (by have := hn 0; have := hn 1; have := hn 2; omega)
    (by have := hn 0; have := hn 1; have := hn 2; omega)
    (tipRay_bare n 0) (tipRay_bare n 1) (by simp) first last v (by simpa using same)
  · intro i _
    exact different_arm_outside n 0 2 (by decide) _ i
  · intro i _
    exact different_arm_outside n 1 2 (by decide) _ i

/-- The exact necessary third-leg condition, independently of either marked
leg length or the choice of initial alpha order. -/
theorem three_tip_extreme_requires_unit (n : Fin 3 → ℕ) (hn : ∀ i, 0 < n i)
    {a b : ℕ} (f : AlphaIndexing (starPathGraph n) a b)
    (first : classIndex (f.vertex (tipRay n 0 0)) = 0)
    (last : classDeficit (f.vertex (tipRay n 1 0)) = 0) : n 2 = 1 := by
  by_contra h
  exact three_tip_extreme_obstruction n hn f (by have := hn 2; omega) first last

end ExactPath.TipGap
