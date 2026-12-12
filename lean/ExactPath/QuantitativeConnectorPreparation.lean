import ExactPath.QuantitativeConnectorTail

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- The midpoint obstruction is absent for an odd half-order. -/
theorem exists_high_offset_path_short (k y : ℕ) (hk : 2*y+2≤k)
    (hpar : k%2=0 ∨ k%4=3) :
    ∃ hkpos : 0<k, ∃ g : AlphaLabeling (SimpleGraph.pathGraph k) (k-1),
      (g.label (pathFirst hkpos)).val=g.cut+y := by
  rcases hpar with hpar | hpar
  · have he : k=2*(k/2) := by omega
    obtain ⟨g,hc,hf,_⟩ := exists_even_high_path (k/2) y (by omega)
    have result : ∃ hp : 0<2*(k/2), ∃ g :
        AlphaLabeling (SimpleGraph.pathGraph (2*(k/2))) (2*(k/2)-1),
        (g.label (pathFirst hp)).val=g.cut+y := ⟨by omega,g,by omega⟩
    rw [←he] at result
    exact result
  · let t := k/2
    have he : k=2*t+1 := by dsimp [t]; omega
    obtain ⟨g,hc,hf,_⟩ := exists_odd_alpha_labeling_path t (t-y)
      (by omega) (Or.inr (by dsimp [t]; omega))
    have result : ∃ hp : 0<2*t+1, ∃ F :
        AlphaLabeling (SimpleGraph.pathGraph (2*t+1)) (2*t+1-1),
        (F.label (pathFirst hp)).val=F.cut+y := by
      refine ⟨by omega,g.complement,?_⟩
      change (Fin.revPerm (g.label _)).val=2*t+1-g.cut+y
      rw [rev_value,hf,hc]
      omega
    rw [←he] at result
    exact result

/-- A short pendant preparation preserves every original label by translation. -/
theorem exists_graceful_pendant_preserving (f : GracefulLabeling G n) (r : V)
    (h : ℕ) (hh : 2*n+2≤h) (hpar : h%2=0 ∨ h%4=3) :
    ∃ F : GracefulLabeling (pendantGraph G r h) (n+h),
      ∃ d, ∀ v, (F.label (.inl v)).val=d+(f.label v).val := by
  obtain ⟨hp,g,hm⟩ := exists_high_offset_path_short h (f.label r).val
    (by have := (f.label r).isLt; omega) hpar
  have result : ∃ F : GracefulLabeling
      (bridgeGraph G (SimpleGraph.pathGraph h) r (pathFirst hp)) (n+(h-1)+1),
      ∃ d, ∀ v, (F.label (.inl v)).val=d+(f.label v).val := by
    refine ⟨f.blockJoin g r (pathFirst hp) hm,g.cut,?_⟩
    intro v
    rfl
  rw [show n+(h-1)+1=n+h by omega,←pendantGraph_eq_bridge G r h hp] at result
  exact result

/-- Four consecutive lengths cover both connector parities without the forbidden path class. -/
theorem exists_preparation_length (C L : ℕ) :
    (∃ h, 2*C+2≤h ∧ h≤2*C+5 ∧ (L-h)%2=1 ∧
      (h%2=0 ∨ h%4=3)) ∨ L<2*C+5 := by
  by_cases hL : L<2*C+5
  · exact Or.inr hL
  · left
    by_cases hl : L%2=1
    · exact ⟨2*C+2,by omega,by omega,by omega,Or.inl (by omega)⟩
    · by_cases hc : C%2=0
      · exact ⟨2*C+3,by omega,by omega,by omega,Or.inr (by omega)⟩
      · exact ⟨2*C+5,by omega,by omega,by omega,Or.inr (by omega)⟩

/-- Prepare a large marked rank using only the order of the graceful core. -/
theorem exists_quantitative_preparation (f : GracefulLabeling G n) (r : V)
    (C L b : ℕ) (hn : n+1≤C) (hb : b≤C) (hL : 14*C+24≤L) :
    ∃ h, 2*C+2≤h ∧ h≤2*C+5 ∧ (L-h)%2=1 ∧ ∃ hp : 0<h,
      ∃ F : GracefulLabeling (pendantGraph G r h) (n+h),
        b≤(F.label (pendantTip h hp)).val ∧
        (F.label (pendantTip h hp)).val≤3*C+4 ∧
        ∃ d, (∀ v, (F.label (.inl v)).val=d+(f.label v).val) ∨
          (∀ v, (F.label (.inl v)).val+(f.label v).val=d) := by
  obtain (⟨h,hlo,hhi,hpar,hmod⟩ | hbad) := exists_preparation_length C L
  · have hp : 0<h := by omega
    obtain ⟨F,d,hold⟩ := exists_graceful_pendant_preserving f r h (by omega) hmod
    refine ⟨h,hlo,hhi,hpar,hp,?_⟩
    by_cases hs : b≤(F.label (pendantTip h hp)).val
    · exact ⟨F,hs,by have := (F.label (pendantTip h hp)).isLt; omega,d,Or.inl hold⟩
    · refine ⟨F.complement,?_,?_,n+h-d,Or.inr ?_⟩
      · change b≤(Fin.revPerm (F.label (pendantTip h hp))).val
        rw [rev_value]; omega
      · change (Fin.revPerm (F.label (pendantTip h hp))).val≤3*C+4
        rw [rev_value]; omega
      · intro v
        change (Fin.revPerm (F.label (.inl v))).val+(f.label v).val=n+h-d
        rw [rev_value,hold]
        have hv := (F.label (.inl v)).isLt
        rw [hold] at hv
        omega
  · omega

end ExactPath
