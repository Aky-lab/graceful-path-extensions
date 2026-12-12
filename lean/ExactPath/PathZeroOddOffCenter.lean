import ExactPath.PathZeroEven

/-! # Off-center majority-class zero marks on odd paths

This proves the even-position, noncentral portion of the prescribed-zero
path theorem. Central marks are deliberately not claimed here.
-/
namespace ExactPath.PathZero
open IsAlphaPathOrder

theorem odd_low (b r : ℕ) (hr : 2*r<b) :
    ∃ f, IsAlphaPathOrder (b+1) b f ∧ f (2*r)=0 := by
  by_cases hex : b=3*r+1
  · subst b
    let p := 2*r+1
    obtain ⟨g,hg,hg0,_⟩ := exists_odd_alpha_path_order r r le_rfl
      (by by_cases h : r=0; exact Or.inl h; exact Or.inr (by omega))
    have hf := middle_alpha r
    have hfl : middle r (2*p-1)=p-1-r := by
      rw [middle_last]; dsimp [p]; omega
    have hj := join_alpha (show 0<p by dsimp [p]; omega)
      (show 0<(r+1)+r by omega) hf hg hfl
      (show r<p by dsimp [p]; omega) hg0
    have h1 : p+(r+1)=3*r+1+1 := by dsimp [p]; omega
    have h2 : p+r=3*r+1 := by dsimp [p]; omega
    rw [h1,h2] at hj
    refine ⟨join p (middle r) g,hj,?_⟩
    simp [join,p,middle,RangePerm.append,show 2*r<2*(2*r+1) by omega]
  · let p := r+1
    let c := b-p
    have hp : 0<p := by dsimp [p]; omega
    have hc : r≤c := by dsimp [p,c]; omega
    have hcentral : c=0 ∨ c≠2*r := by right; dsimp [c,p]; omega
    obtain ⟨g,hg,hg0,_⟩ := exists_odd_alpha_path_order c r hc hcentral
    let f := reflect p p (fun i => i/2)
    have hf : IsAlphaPathOrder p p f := (walecki (Or.inl rfl)).reflect_alpha
    have hfl : f (2*p-1)=p-1-r := by
      simp only [f,reflect]; split_ifs <;> dsimp [p] at * <;> omega
    have hj := join_alpha hp (show 0<(c+1)+c by omega) hf hg hfl
      (show r<p by dsimp [p]; omega) hg0
    have h1 : p+(c+1)=b+1 := by dsimp [c,p]; omega
    have h2 : p+c=b := by dsimp [c,p]; omega
    rw [h1,h2] at hj
    refine ⟨join p f g,hj,?_⟩
    simp only [join,f,reflect]; split_ifs <;> dsimp [p] at * <;> omega

/-- Two unequal even arms form an odd path whose junction has rank zero.
The cut is its majority-class size. -/
theorem odd_unequal_even_arms (u v : ℕ) (hne : u≠v) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph (2*(u+v)+1)) (2*(u+v)),
      f.cut=u+v+1 ∧ (f.label ⟨2*u,by omega⟩).val=0 := by
  have first : ∀ r : ℕ, (hr : 2*r<u+v) →
      ∃ f : AlphaLabeling (SimpleGraph.pathGraph (2*(u+v)+1)) (2*(u+v)),
        f.cut=u+v+1 ∧ (f.label ⟨2*r,by omega⟩).val=0 := by
    intro r hr
    obtain ⟨g,hg,h0⟩ := odd_low (u+v) r hr
    have hn : 0<(u+v+1)+(u+v) := by omega
    have main : ∀ hj : 2*r<(u+v+1)+(u+v),
        ∃ f : AlphaLabeling (SimpleGraph.pathGraph ((u+v+1)+(u+v)))
          ((u+v+1)+(u+v)-1),
          f.cut=u+v+1 ∧ (f.label ⟨2*r,hj⟩).val=0 := by
      intro hj
      refine ⟨(hg.toAlphaIndexing hn).toAlphaLabeling,rfl,?_⟩
      rw [toAlphaLabeling_value]
      simp [h0]
    rw [show (u+v+1)+(u+v)=2*(u+v)+1 by omega,
      show 2*(u+v)+1-1=2*(u+v) by omega] at main
    exact main (by omega)
  by_cases huv : u<v
  · exact first u (by omega)
  · obtain ⟨g,hc,h0⟩ := first v (by omega)
    refine ⟨g.pullback (reversal _),hc,?_⟩
    change (g.label (Fin.revPerm ⟨2*u,by omega⟩)).val=0
    have hv : (Fin.revPerm (⟨2*u,by omega⟩ : Fin (2*(u+v)+1)))=⟨2*v,by omega⟩ := by
      apply Fin.ext
      simp only [Fin.revPerm_apply,Fin.val_rev]
      omega
    rw [hv]; exact h0

end ExactPath.PathZero
