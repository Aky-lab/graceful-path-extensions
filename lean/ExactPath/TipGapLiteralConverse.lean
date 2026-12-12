import ExactPath.TipGapLiteralExtension

namespace ExactPath.TipGap.Finite
open RegularGap

/-- A literal sequential extension of the actual encoded graph is exactly an
encoded extension, not just a necessary numerical test. -/
theorem literal_sequential_encoded {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (hh : HasSequential (codeGraph p) r) : EncodedSequential p r := by
  obtain ⟨m,f,h,t,F,H,hF,hH⟩ := hh
  have hcard := Fintype.card_congr f.label
  simp only [Fintype.card_fin] at hcard
  have hmn : m=n := by omega
  subst m
  let e1 := appendGraphIso hp r
  let e2 := secondAppendIso hp r
  refine ⟨f,h,t,F.pullback e1.symm,H.pullback e2.symm,?_,?_⟩
  · intro v
    obtain ⟨w,rfl⟩ := e1.surjective v
    change (F.label (e1.symm (e1 w))).val = _
    rw [e1.symm_apply_apply,hF]
    cases w with
    | inl w => simp [e1,firstNat,sumRanks]
    | inr w => fin_cases w; simp [e1,firstNat,sumRanks]
  · intro v
    obtain ⟨w,rfl⟩ := e2.surjective v
    change (H.label (e2.symm (e2 w))).val = _
    rw [e2.symm_apply_apply,hH]
    cases w with
    | inl w =>
      simp only [sumRanks,Sum.elim_inl,e2,secondAppendIso_old,extend_old]
      rw [hF]
      cases w with
      | inl w => simp [firstNat,sumRanks]
      | inr w => fin_cases w; simp [firstNat,sumRanks]
    | inr w =>
      fin_cases w
      simp [e2,sumRanks]

theorem literal_adjacent_encoded {n : ℕ} {p : ParentCode n} (hp : GoodParent p)
    (r : Fin (n+1)) (hh : HasAdjacent (codeGraph p) r) : EncodedAdjacent p r := by
  obtain ⟨m,f,x,y,hxy,H,hH⟩ := hh
  have hcard := Fintype.card_congr f.label
  simp only [Fintype.card_fin] at hcard
  have hmn : m=n := by omega
  subst m
  let e := secondAppendIso hp r
  refine ⟨f,x,y,hxy,H.pullback e.symm,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := e.surjective v
  change (H.label (e.symm (e w))).val = _
  rw [e.symm_apply_apply,hH]
  rcases w with (w|w)|w
  · simp [e,jointNat,sumRanks]
  · fin_cases w; simp [e,jointNat,sumRanks]
  · fin_cases w; simp [e,jointNat,sumRanks]

end ExactPath.TipGap.Finite
