import ExactPath.ComparableSizeBaseline
import ExactPath.ComparableParameters

namespace ExactPath
open scoped BigOperators

/-- Canonical finite pieces with any prescribed positive group counts. -/
theorem exists_piece_group_map {m : ℕ} (k : Fin m → ℕ) (hk : ∀ g,0<k g) :
    ∃ name : Fin (∑ g,k g) → Fin m, Function.Surjective name ∧
      ∀ g,(∑ i,if name i=g then (1:ℝ) else 0)=(k g:ℝ) := by
  classical
  let e : (Σ g : Fin m,Fin (k g)) ≃ Fin (∑ g,k g) :=
    Fintype.equivFinOfCardEq (by simp)
  let name : Fin (∑ g,k g) → Fin m := fun i => (e.symm i).1
  refine ⟨name,?_,?_⟩
  · intro g
    refine ⟨e ⟨g,⟨0,hk g⟩⟩,?_⟩
    simp [name]
  · intro g
    calc
      _ = ∑ a : (Σ g : Fin m,Fin (k g)), if name (e a)=g then (1:ℝ) else 0 :=
        (e.sum_comp _).symm
      _ = _ := by rw [Fintype.sum_sigma]; simp [name]

/-- Explicit `B(m,R), Q(m,R)` reduction to a fully allocated baseline. The only
inputs are the original integer group sizes, their maximum, comparable ratio,
and the large-size threshold. This is the numerical allocation theorem; no
graph gracefulness or contraction is asserted here. -/
theorem exists_comparable_baseline_allocation {m : ℕ} (hm : 2≤m)
    (R : ℝ) (hR : 1≤R) (S : Fin m → ℕ) (a : Fin m)
    (hlo : ∀ g,(S a:ℝ)/R≤S g) (hhi : ∀ g,S g≤S a)
    (hlarge : comparableSizeBound m R<S a) :
    ∃ q : ℕ, m≤q ∧ q≤comparableQuotientBound m R ∧
    ∃ name : Fin q → Fin m, Function.Surjective name ∧
    ∃ p : Fin q → ℕ, (∀ i,p i≤1) ∧
      (∀ g,(∑ i,if name i=g then p i else 0)=S g%2) ∧
    let H := ∑ g,S g/2
    let d : Fin m → ℤ := fun g => (S g/2:ℕ) -
      (∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)
    ((∑ g,S g)=∑ i,PieceBaseline.size H p i) ∧
    (∀ g,2*d g=(S g:ℤ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0)) ∧
    (∑ g,d g)=0 ∧
    100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤(H/q:ℕ) := by
  classical
  obtain ⟨K,_,_,k,_,hk,hmq,hqQ,herr,hX⟩ := comparable_normalized_parameters
    hm R (S a:ℝ) hR (fun g => (S g:ℝ)) a rfl hlo
    (fun g => by dsimp only; exact_mod_cast hhi g) (by exact_mod_cast hlarge)
  obtain ⟨name,hcovers,hcounts⟩ := exists_piece_group_map k hk
  obtain ⟨p,hp,hpar⟩ := PieceBaseline.exists_group_parity name hcovers
    (fun g => S g%2) (fun g => by dsimp only; omega)
  refine ⟨∑ g,k g,hmq,hqQ,name,hcovers,p,hp,hpar,?_,?_,?_⟩
  · exact baseline_total_from_group_parity name p S (by omega) hpar
  · exact (baseline_integer_group_demands name _ p S hpar).1
  · apply comparable_actual_integer_baseline_sufficient name p S ((S a:ℝ)/K)
      (comparableQuotientBound m R:ℝ) hm hmq (by exact_mod_cast hqQ) hX hp hpar
    intro g
    rw [hcounts]
    have hh := (herr g).le
    simpa [comparableGrid] using hh

end ExactPath
