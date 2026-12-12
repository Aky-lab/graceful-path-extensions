import ExactPath.TwoPointPathGraph

/-! # A prescribed zero on every even-order path

Self-contained constructions from endpoint orders, not an invocation of the
Rosa/Cattell existence theorem. The full source theorem has exactly one
exception (the center of P5); this file asserts only its even-order part.
-/
namespace ExactPath.PathZero
open IsAlphaPathOrder

/-- An initial reversed Walecki piece puts both class indices zero at a
prescribed consecutive pair before the midpoint. -/
theorem even_pair (b r : ℕ) (hr : 2*r+2 ≤ b) :
    ∃ f, IsAlphaPathOrder b b f ∧ f (2*r)=0 ∧ f (2*r+1)=0 := by
  let p := r+1
  let c := b-p
  have hp : 0<p := by dsimp [p]; omega
  have hc : r<c := by dsimp [p,c]; omega
  have hsum : p+c=b := by dsimp [p,c]; omega
  obtain ⟨g,hg,hg0,_⟩ := exists_even_alpha_path_order c r hc
  let f := reflect p p (fun i => i/2)
  have hf : IsAlphaPathOrder p p f := (walecki (Or.inl rfl)).reflect_alpha
  have hfl : f (2*p-1)=p-1-r := by
    simp only [f,reflect]; split_ifs <;> dsimp [p] at * <;> omega
  have hj := join_alpha hp (show 0<c+c by omega) hf hg hfl
    (show r<p by dsimp [p]; omega) hg0
  rw [hsum] at hj
  refine ⟨join p f g,hj,?_,?_⟩
  all_goals simp only [join, f, reflect]; split_ifs <;> dsimp [p] at * <;> omega

/-- Even positions strictly before the midpoint include the special middle
construction when the half-order is odd. -/
theorem even_low (b r : ℕ) (hr : 2*r<b) :
    ∃ f, IsAlphaPathOrder b b f ∧ f (2*r)=0 := by
  by_cases h : b=2*r+1
  · subst b
    refine ⟨middle r,middle_alpha r,?_⟩
    simp [middle, RangePerm.append]
  · obtain ⟨f,hf,h0,_⟩ := even_pair b r (by omega)
    exact ⟨f,hf,h0⟩

/-- Reverse the literal vertices of a path. -/
def reversal (n : ℕ) : SimpleGraph.pathGraph n ≃g SimpleGraph.pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro x y
    simp only [SimpleGraph.pathGraph_adj]
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hx := x.isLt
    have hy := y.isLt
    omega

/-- A mark in the first half of an even-order path can be zero, with the
balanced cut retained even when complementation is needed. -/
theorem even_first_half (b : ℕ) (j : Fin (b+b)) (hj : j.val<b) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph (b+b)) (b+b-1),
      f.cut=b ∧ (f.label j).val=0 := by
  have hb : 0<b+b := by omega
  by_cases he : j.val%2=0
  · obtain ⟨g,hg,hg0⟩ := even_low b (j.val/2) (by omega)
    refine ⟨(hg.toAlphaIndexing hb).toAlphaLabeling,rfl,?_⟩
    rw [toAlphaLabeling_value]
    simp only [he,if_true]
    simpa only [show 2*(j.val/2)=j.val by omega] using hg0
  · obtain ⟨g,hg,_,hg0⟩ := even_pair b (j.val/2) (by omega)
    let f := (hg.toAlphaIndexing hb).toAlphaLabeling
    refine ⟨f.complement,?_,?_⟩
    · change b+b-1+1-b=b; omega
    · change (Fin.revPerm (f.label j)).val=0
      rw [rev_value]
      dsimp [f]
      rw [toAlphaLabeling_value]
      simp only [he,if_false]
      rw [show j.val=2*(j.val/2)+1 by omega,hg0]
      omega

/-- Every prescribed vertex of an even-order path has an alpha labeling
with that vertex at zero. There is no exceptional even order. -/
theorem even (b : ℕ) (j : Fin (2*b)) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph (2*b)) (2*b-1),
      f.cut=b ∧ (f.label j).val=0 := by
  have main : ∀ j : Fin (b+b),
      ∃ f : AlphaLabeling (SimpleGraph.pathGraph (b+b)) (b+b-1),
        f.cut=b ∧ (f.label j).val=0 := by
    intro j
    by_cases hj : j.val<b
    · exact even_first_half b j hj
    · have hr : (Fin.revPerm j).val<b := by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have := j.isLt; omega
      obtain ⟨f,hc,h0⟩ := even_first_half b (Fin.revPerm j) hr
      exact ⟨f.pullback (reversal (b+b)),hc,h0⟩
  rw [show b+b=2*b by omega] at main
  exact main j

end ExactPath.PathZero
