import ExactPath.InternalEdgeInsertionGraph

namespace ExactPath.InternalEdgeInsertion
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- The source's exact four-p insertion lemma, including the literal old-vertex
outward/inward offset laws after replacing the chosen original edge. -/
theorem internal_edge_insertion (f : AlphaLabeling G n) (x y : V)
    (hxy : G.Adj x y) (hx : (f.label x).val<f.cut) (p : ℕ)
    (hbound : max (f.label x).val ((f.label y).val-f.cut)<p) :
    ∃ F : AlphaLabeling (subdivideEdge G x y (4*p)) (n+4*p),
      ∀ v,(F.low (.inl v) ↔ f.low v) ∧
        F.outward (.inl v)=p+f.classSize v-1-f.outward v ∧
        F.inward (.inl v)=p+f.outward v := by
  have hy : f.cut≤(f.label y).val := by
    rcases f.cross hxy with h | h <;> omega
  have hpx : f.outward x<p := by
    simp only [AlphaLabeling.outward,if_pos hx]
    exact lt_of_le_of_lt (le_max_left _ _) hbound
  have hpy : f.inward y<p := by
    have hyl := (f.label y).isLt
    have hc := f.cut_le
    simp only [AlphaLabeling.inward,AlphaLabeling.classSize,AlphaLabeling.outward,
      if_neg (Nat.not_lt.mpr hy)]
    have hh := lt_of_le_of_lt (le_max_right _ _) hbound
    omega
  obtain ⟨hp,F,hF⟩ := exists_exchanged_alpha f x y hxy p hx hpx hpy
  let e := spliceIso G x y p hp
  let A := F.pullback e.symm
  have hA : ∃ A : AlphaLabeling (subdivideEdge G x y (2*p+2*p)) (n+2*p+2*p),
      ∀ v,(A.low (.inl v) ↔ f.low v) ∧
        A.outward (.inl v)=p+f.classSize v-1-f.outward v ∧
        A.inward (.inl v)=p+f.outward v := by
    refine ⟨A,?_⟩
    intro v
    have he : e.symm (.inl v)=oldVertex p v := by
      apply e.injective
      simp [e]
    have h := hF v
    have hv := f.outward_add_inward v
    dsimp [A]
    rw [he]
    exact ⟨h.1,by omega,by omega⟩
  rw [show 4*p=2*p+2*p by omega, ← Nat.add_assoc]
  exact hA

/-- Band inversion gives the alternative bound in the source. After both
inversions the retained old outward and inward offsets each increase by p. -/
theorem internal_edge_insertion_inverted (f : AlphaLabeling G n) (x y : V)
    (hxy : G.Adj x y) (hx : (f.label x).val < f.cut) (p : ℕ)
    (hbound : max (f.cut-1-(f.label x).val) (n-(f.label y).val) < p) :
    ∃ F : AlphaLabeling (subdivideEdge G x y (4*p)) (n+4*p),
      ∀ v, (F.low (.inl v) ↔ f.low v) ∧
        F.outward (.inl v)=p+f.outward v ∧
        F.inward (.inl v)=p+f.inward v := by
  have hy : f.cut ≤ (f.label y).val := by
    rcases f.cross hxy with h | h <;> omega
  have hx' : (f.invertBands.label x).val < f.invertBands.cut :=
    (AlphaLabeling.invertBands_low f x).mpr hx
  have hb : max (f.invertBands.label x).val
      ((f.invertBands.label y).val-f.invertBands.cut)<p := by
    rw [AlphaLabeling.invertBands_label,AlphaLabeling.invertBands_label,
      AlphaLabeling.invertBands_cut,if_pos hx,if_neg (Nat.not_lt.mpr hy)]
    have hv := (f.label y).isLt
    have hc := f.cut_le
    omega
  obtain ⟨F,hF⟩ := internal_edge_insertion f.invertBands x y hxy hx' p hb
  refine ⟨F,?_⟩
  intro v
  have h := hF v
  simp only [AlphaLabeling.invertBands_low,AlphaLabeling.invertBands_classSize,
    AlphaLabeling.invertBands_outward] at h
  have hv := f.outward_add_inward v
  exact ⟨h.1,by omega,h.2.2⟩

end ExactPath.InternalEdgeInsertion
