import ExactPath.ComparableSizeCorrected

namespace ExactPath
open scoped BigOperators

/-- Counts are chosen before any depth order; the actual corrected sizes are
available afterward for every ordering of those groups. Thus this numerical
construction does not constrain the eventual quotient labeling. -/
theorem exists_order_flexible_comparable_allocation {m : ℕ} (hm : 2≤m)
    (R : ℝ) (hR : 1≤R) (S : Fin m → ℕ) (a : Fin m)
    (hlo : ∀ g,(S a:ℝ)/R≤S g) (hhi : ∀ g,S g≤S a)
    (hlarge : comparableSizeBound m R<S a) :
    ∃ k : Fin m → ℕ, (∀ g,0<k g) ∧ m≤∑ g,k g ∧
      (∑ g,k g)≤comparableQuotientBound m R ∧
    ∀ name : Fin (∑ g,k g) → Fin m,
      (∀ g,(∑ i,if name i=g then (1:ℕ) else 0)=k g) →
    ∃ p : Fin (∑ g,k g) → ℕ, (∀ i,p i≤1) ∧
      (∀ g,(∑ i,if name i=g then p i else 0)=S g%2) ∧
    let H := ∑ g,S g/2
    let d : Fin m → ℤ := fun g => (S g/2:ℕ) -
      (∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)
    (∑ g,d g)=0 ∧
    100*(((∑ g,k g):ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤(H/(∑ g,k g):ℕ) ∧
    Nonempty (CorrectedComparableBaseline name H p S d) := by
  classical
  obtain ⟨K,_,_,k,_,hk,hmq,hqQ,herr,hX⟩ := comparable_normalized_parameters
    hm R (S a:ℝ) hR (fun g => (S g:ℝ)) a rfl hlo
    (fun g => by dsimp only; exact_mod_cast hhi g) (by exact_mod_cast hlarge)
  refine ⟨k,hk,hmq,hqQ,?_⟩
  intro name hcounts
  have hcovers : Function.Surjective name := by
    intro g
    by_contra hn
    have hh : (∑ i,if name i=g then (1:ℕ) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : name i≠g := by intro he; exact hn ⟨i,he⟩
      simp [hne]
    have := hk g
    rw [hcounts] at hh
    omega
  obtain ⟨p,hp,hpar⟩ := PieceBaseline.exists_group_parity name hcovers
    (fun g => S g%2) (fun g => by dsimp only; omega)
  have he (g : Fin m) : |(S g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*((S a:ℝ)/K)|≤
      ((S a:ℝ)/K)/(2000*((m:ℝ)+1)^3) := by
    have hc : (∑ i,if name i=g then (1:ℝ) else 0)=(k g:ℝ) := by exact_mod_cast hcounts g
    rw [hc]
    simpa [comparableGrid] using (herr g).le
  have hb := comparable_actual_integer_baseline_sufficient name p S ((S a:ℝ)/K)
    (comparableQuotientBound m R:ℝ) hm hmq (by exact_mod_cast hqQ) hX hp hpar he
  refine ⟨p,hp,hpar,hb.1,by simpa only [Nat.cast_sum] using hb.2,?_⟩
  exact exists_corrected_comparable_baseline (by omega) name hcovers _ p S _
    (baseline_integer_group_demands name _ p S hpar).1 hb.1 hb.2

end ExactPath
