import ExactPath.EvenTailOffsets

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Two even extensions, with band reversal between them, realize both tip
margins while controlling every original vertex's offsets. -/
theorem exists_two_wing_offsets (f : AlphaLabeling G n) (r : V) (p q : ℕ)
    (hp : f.outward r<p) (hq : p+f.inward r<q) :
    ∃ hpos : 0<2*p+2*q, ∃ F :
      AlphaLabeling (pendantGraph G r (2*p+2*q)) (n+2*p+2*q),
      F.cut=f.cut+p+q ∧
      (∀ v, (F.low (.inl v) ↔ f.low v) ∧
        F.outward (.inl v)=q+f.inward v ∧
        F.inward (.inl v)=p+f.outward v ∧
        F.classSize (.inl v)=f.classSize v+p+q) ∧
      (F.low (pendantTip (2*p+2*q) hpos) ↔ f.low r) ∧
      F.outward (pendantTip (2*p+2*q) hpos)=p+f.inward r ∧
      F.inward (pendantTip (2*p+2*q) hpos)=q+f.outward r ∧
      F.classSize (pendantTip (2*p+2*q) hpos)=f.classSize r+p+q := by
  obtain ⟨hp2,A,hAc,hAo,hAl,hAx,hAs⟩ := exists_even_tail_offsets f r p hp
  have hAi : A.inward (pendantTip (2*p) hp2)=p+f.inward r := by
    have h1 := A.outward_add_inward (pendantTip (2*p) hp2)
    have h2 := f.outward_add_inward r
    rw [hAx,hAs] at h1
    omega
  have hq' : A.invertBands.outward (pendantTip (2*p) hp2)<q := by
    rw [AlphaLabeling.invertBands_outward,hAi]
    exact hq
  obtain ⟨hq2,D,hDc,hDo,hDl,hDx,hDs⟩ := exists_even_tail_offsets A.invertBands
    (pendantTip (2*p) hp2) q hq'
  let F := D.concatPendant G r (2*p) (2*q) hp2
  have ht := pendantConcatIso_tip G r (2*p) (2*q) hp2 hq2
  have hinv : (pendantConcatIso G r (2*p) (2*q) hp2).symm
      (pendantTip (2*p+2*q) (by omega))=pendantTip (2*q) hq2 := by
    apply (pendantConcatIso G r (2*p) (2*q) hp2).injective
    rw [(pendantConcatIso G r (2*p) (2*q) hp2).apply_symm_apply,ht]
  refine ⟨by omega,F,?_,?_,?_,?_,?_,?_⟩
  · change D.cut=f.cut+p+q
    rw [hDc,AlphaLabeling.invertBands_cut,hAc]
  · intro v
    have ha := hAo v
    have hd := hDo (.inl v)
    change (D.low (.inl (.inl v)) ↔ f.low v) ∧
      D.outward (.inl (.inl v))=q+f.inward v ∧
      D.inward (.inl (.inl v))=p+f.outward v ∧
      D.classSize (.inl (.inl v))=f.classSize v+p+q
    simp only [AlphaLabeling.invertBands_low,AlphaLabeling.invertBands_outward,
      AlphaLabeling.invertBands_inward,AlphaLabeling.invertBands_classSize] at hd
    exact ⟨hd.1.trans ha.1,by omega,by omega,by omega⟩
  all_goals
    dsimp only [F,AlphaLabeling.concatPendant]
    simp only [AlphaLabeling.pullback_low,AlphaLabeling.pullback_outward,
      AlphaLabeling.pullback_inward,AlphaLabeling.pullback_classSize,hinv]
  · exact hDl.trans ((AlphaLabeling.invertBands_low A _).trans hAl)
  · rw [hDx,AlphaLabeling.invertBands_outward,hAi]
  · have h1 := D.outward_add_inward (pendantTip (2*q) hq2)
    have h2 := f.outward_add_inward r
    rw [hDx,hDs,AlphaLabeling.invertBands_outward,AlphaLabeling.invertBands_classSize,
      hAi,hAs] at h1
    omega
  · rw [hDs,AlphaLabeling.invertBands_classSize,hAs]

end ExactPath
