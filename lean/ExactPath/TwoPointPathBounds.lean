import ExactPath.TwoPointPathGraph

/-! # An explicit sufficient width for the first-pair construction

The sharper proposed cutoff `2*x+1` is not asserted here. The completely
constructive formulas prove the sufficient cutoff `4*x+4`.
-/
namespace ExactPath
namespace TwoPointPath

/-- A first-pair seed can be chosen with minority width at most `3*x+3`. -/
theorem exists_bounded_seed (x : ℕ) :
    ∃ p f, 0<p ∧ x≤p ∧ p≤3*x+3 ∧ IsAlphaPathOrder (p+1) p f ∧
      f 0=x ∧ f 1=0 ∧ f (2*p)=p-x := by
  by_cases hx : x=0
  · subst x
    exact ⟨1, fun i => i/2, by omega, by omega, by omega,
      IsAlphaPathOrder.walecki (Or.inr rfl), rfl, rfl, rfl⟩
  rcases Nat.mod_two_eq_zero_or_one x with hpar | hpar
  · let k := x/2
    have hk : 0<k := by dsimp [k]; omega
    have heq : x=2*k := by dsimp [k]; omega
    refine ⟨3*k, evenIndexSeed k, by omega, by omega, by omega,
      evenIndexSeed_alpha hk, ?_, evenIndexSeed_second k, ?_⟩
    · rw [evenIndexSeed_first, heq]
    · rw [evenIndexSeed_last hk]; omega
  · let k := x/2
    let b := 3*k+3
    have heq : x=2*k+1 := by dsimp [k]; omega
    have hxb : x<b := by dsimp [b]; omega
    obtain ⟨g, hg, hgfirst, hglast⟩ := exists_odd_alpha_path_order x x
      (by omega) (Or.inr (by omega))
    have hf : IsAlphaPathOrder b b (oddIndexSeed k) := oddIndexSeed_alpha k
    have hflast : oddIndexSeed k (2*b-1)=b-1-x := by
      dsimp [b]; rw [oddIndexSeed_last]; omega
    have hj := IsAlphaPathOrder.join_alpha (show 0<b by omega)
      (show 0<(x+1)+x by omega) hf hg hflast hxb hgfirst
    refine ⟨b+x, IsAlphaPathOrder.join b (oddIndexSeed k) g,
      by omega, by omega, by dsimp [b]; omega, ?_, ?_, ?_, ?_⟩
    · simpa only [show b+(x+1)=b+x+1 by omega] using hj
    · simp [IsAlphaPathOrder.join, show 0<2*b by omega, heq]
    · simp [IsAlphaPathOrder.join, show 1<2*b by omega]
    · simp only [IsAlphaPathOrder.join, show ¬2*(b+x)<2*b by omega,
        if_false, show 2*(b+x)-2*b=2*x by omega, hglast]
      omega

/-- An explicit sufficient size for the initial class-index pair `(x,0)`. -/
theorem exists_of_large (p x : ℕ) (hp : 4*x+4≤p) :
    ∃ f, IsAlphaPathOrder (p+1) p f ∧ f 0=x ∧ f 1=0 ∧ f (2*p)=p-x := by
  obtain ⟨q, f, hq, hxq, hbound, hf, hf0, hf1, hflast⟩ := exists_bounded_seed x
  let t := p-q
  have hxt : x<t := by dsimp [t]; omega
  have hsum : q+t=p := by dsimp [t]; omega
  obtain ⟨g, hg, hg0, hglast⟩ := exists_even_alpha_path_order t x hxt
  refine ⟨extendOdd q f g, ?_, ?_, ?_, ?_⟩
  · simpa only [hsum] using extendOdd_alpha hf hg hxq hxt hflast hg0
  · rw [extendOdd_first, hf0]
  · rw [extendOdd_second hq, hf1]
  · rw [←hsum]; exact extendOdd_last hxt hglast

/-- The complementary first-pair form in the original class-index convention. -/
theorem exists_reflected_of_large (p x : ℕ) (hp : 4*x+4≤p) :
    ∃ f, IsAlphaPathOrder (p+1) p f ∧ f 0=p-x ∧ f 1=p-1 ∧ f (2*p)=x := by
  obtain ⟨f, hf, hf0, hf1, hflast⟩ := exists_of_large p x hp
  refine ⟨IsAlphaPathOrder.reflect (p+1) p f, hf.reflect_alpha, ?_, ?_, ?_⟩
  · simp [IsAlphaPathOrder.reflect, hf0]
  · simp [IsAlphaPathOrder.reflect, hf1]
  · simp only [IsAlphaPathOrder.reflect, show (2*p)%2=0 by omega,
      if_true, hflast]
    omega

/-- An actual path-labeling witness with an explicit sufficient width bound. -/
theorem exists_labeling_of_large (p x : ℕ) (hp : 4*x+4≤p) :
    ∃ g : AlphaLabeling (SimpleGraph.pathGraph (2*p+1)) (2*p),
      g.cut=p ∧
      (g.label ⟨0, by omega⟩).val=p+x ∧
      (g.label ⟨1, by omega⟩).val=p-1 ∧
      (g.label ⟨2*p, by omega⟩).val=2*p-x := by
  obtain ⟨f, hf, hf0, hf1, hflast⟩ := exists_of_large p x hp
  exact exists_labeling_of_order (by omega) hf hf0 hf1 hflast

end TwoPointPath
end ExactPath
