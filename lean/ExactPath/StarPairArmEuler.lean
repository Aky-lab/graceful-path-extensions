import ExactPath.StarPairArmCore

namespace ExactPath.StarPairArm
universe u

lemma multiplicity_at {L : Type u} [Fintype L] (count : L → ℕ)
    (q : L → ℤ) (hq : Function.Injective q) (x : L) :
    EulerState.multiplicity (fun i : Σ x, Fin (count x) => q i.1) (q x) = count x := by
  classical
  rw [EulerState.multiplicity_sigma]
  change (∑ z : {y // q y = q x}, count z.val) = count (⟨x,rfl⟩ : {y // q y = q x}).val
  apply Finset.sum_eq_single (s := Finset.univ)
    (f := fun z : {y // q y = q x} => count z.val) ⟨x, rfl⟩
  · intro y _ h
    exact (h (Subtype.ext (hq y.property))).elim
  · simp

lemma multiplicity_zero {L : Type u} [Fintype L] (count : L → ℕ)
    (q : L → ℤ) (j : ℤ) (h : ¬∃ x, q x = j) :
    EulerState.multiplicity (fun i : Σ x, Fin (count x) => q i.1) j = 0 := by
  classical
  unfold EulerState.multiplicity
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact h ⟨i.1, (Finset.mem_filter.mp hi).2⟩

lemma multiplicity_odd {L : Type u} [Fintype L] (count : L → ℕ)
    (q : L → ℤ) (hq : Function.Injective q) (j : ℤ) :
    Odd (EulerState.multiplicity (fun i : Σ x, Fin (count x) => q i.1) j) ↔
      ∃ x, q x = j ∧ Odd (count x) := by
  by_cases h : ∃ x, q x = j
  · obtain ⟨x, rfl⟩ := h
    rw [multiplicity_at count q hq]
    constructor
    · exact fun hx => ⟨x, rfl, hx⟩
    · rintro ⟨y, hy, ho⟩
      simpa [hq hy] using ho
  · rw [multiplicity_zero count q j h]
    simp only [Nat.not_odd_zero, false_iff, not_exists, not_and]
    intro x hx
    exact (h ⟨x,hx⟩).elim

/-- The sorted blocks give the exact Euler support-and-parity criterion, including
an unused distinguished leaf and an entirely empty request set. -/
theorem sorted_criterion {L : Type u} [Fintype L] {m : ℕ}
    (e : L ≃ Fin m) (count : L → ℕ) (o p : ℕ) (hbound : o+p+1 ≤ m)
    (hodd : ∀ x, Odd (count x) ↔ 1 ≤ (e x).val ∧ (e x).val ≤ o)
    (hpositive : ∀ x, 0 < count x ↔
      ((e x).val = 0 ∧ 0 < count x) ∨
        (1 ≤ (e x).val ∧ (e x).val ≤ o+p)) :
    let q : (Σ x, Fin (count x)) → ℤ := fun i => 1 - (e i.1).val
    IsEmpty (Σ x, Fin (count x)) ∨
      (EulerState.ConsecutiveBins q ∧ (∃ i, q i = 0 ∨ q i = 1) ∧
        ((∀ v, Even (EulerState.multiplicity q v + EulerState.multiplicity q (v+1))) ∨
          ∃ t, (0 : ℤ) ≠ t ∧ ∀ v,
            Odd (EulerState.multiplicity q v + EulerState.multiplicity q (v+1)) ↔
              v = 0 ∨ v = t)) := by
  classical
  dsimp only
  let q : L → ℤ := fun x => 1 - (e x).val
  have hq : Function.Injective q := by
    intro x y h
    apply e.injective
    apply Fin.ext
    dsimp [q] at h
    omega
  have hoddbin : ∀ j, Odd (EulerState.multiplicity
      (fun i : Σ x, Fin (count x) => q i.1) j) ↔ 1-(o:ℤ) ≤ j ∧ j ≤ 0 := by
    intro j
    rw [multiplicity_odd count q hq]
    constructor
    · rintro ⟨x,hx,hox⟩
      have := (hodd x).mp hox
      dsimp [q] at hx
      omega
    · rintro ⟨hl,hu⟩
      let i : Fin m := ⟨(1-j).toNat, by omega⟩
      refine ⟨e.symm i, ?_, ?_⟩
      · simp [q, i]; omega
      · rw [hodd, Equiv.apply_symm_apply]
        dsimp [i]
        omega
  by_cases hempty : IsEmpty (Σ x, Fin (count x))
  · exact Or.inl hempty
  right
  have hrequest (j : ℤ) (hl : 1-(o+p:ℕ) ≤ j) (hu : j ≤ 0) :
      ∃ i : Σ x, Fin (count x), q i.1 = j := by
    let k : Fin m := ⟨(1-j).toNat, by omega⟩
    have hk : 0 < count (e.symm k) := by
      apply (hpositive _).mpr
      right
      rw [Equiv.apply_symm_apply]
      dsimp [k]
      omega
    refine ⟨⟨e.symm k, ⟨0,hk⟩⟩, ?_⟩
    simp [q,k]; omega
  have hbounds (i : Σ x, Fin (count x)) :
      1-(o+p:ℕ) ≤ q i.1 ∧ q i.1 ≤ 1 := by
    have h := (hpositive i.1).mp (by have := i.2.isLt; omega)
    dsimp [q]
    rcases h with h | h <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro x y j hx hy
    change q x.1 ≤ j at hx
    change j ≤ q y.1 at hy
    have hb := hbounds x
    have hb' := hbounds y
    by_cases hj : j = 1
    · exact ⟨y, by dsimp [q] at *; omega⟩
    · exact hrequest j (by omega) (by omega)
  · obtain ⟨i⟩ := not_isEmpty_iff.mp hempty
    by_cases h : o+p = 0
    · exact ⟨i, Or.inr (by change q i.1 = 1; have := hbounds i; omega)⟩
    · obtain ⟨i,hi⟩ := hrequest 0 (by omega) (by omega)
      exact ⟨i, Or.inl hi⟩
  · by_cases ho : o = 0
    · left
      intro v
      have h1 := hoddbin v
      have h2 := hoddbin (v+1)
      have he1 : Even (EulerState.multiplicity (fun i : Σ x, Fin (count x) => q i.1) v) := by
        rw [← Nat.not_odd_iff_even]
        rw [h1]
        omega
      have he2 : Even (EulerState.multiplicity (fun i : Σ x, Fin (count x) => q i.1) (v+1)) := by
        rw [← Nat.not_odd_iff_even]
        rw [h2]
        omega
      exact he1.add he2
    · right
      refine ⟨-(o:ℤ), by omega, ?_⟩
      intro v
      change Odd (EulerState.multiplicity (fun i : Σ x, Fin (count x) => q i.1) v +
        EulerState.multiplicity (fun i : Σ x, Fin (count x) => q i.1) (v+1)) ↔ _
      rw [Nat.odd_add, ← Nat.not_odd_iff_even, hoddbin, hoddbin]
      omega

end ExactPath.StarPairArm
