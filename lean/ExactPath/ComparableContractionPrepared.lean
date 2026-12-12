import ExactPath.ComparableContractionAllocation

namespace ExactPath.ComparableContraction
open scoped BigOperators

/-- Maximum actual original-group order, computed without a supplied numbering. -/
noncomputable def maxGroupSize {E : Type} [Fintype E] (S : E → ℕ) : ℕ :=
  Finset.univ.sup S

/-- Named finite groups admit a bounded count allocation before their depth order
is known. The maximizing group and its finite numbering are derived internally. -/
theorem exists_max_flexible_allocation {E : Type} [Fintype E] {m : ℕ}
    (e : E ≃ Fin m) (hm : 2≤m) (R : ℝ) (hR : 1≤R)
    (S : E → ℕ) (hcomp : ∀ g,(maxGroupSize S:ℝ)/R≤S g)
    (hlarge : comparableSizeBound m R<maxGroupSize S) :
    ∃ k : E → ℕ, (∀ g,0<k g) ∧ m≤∑ g,k g ∧
      (∑ g,k g)≤comparableQuotientBound m R ∧
    ∀ q (dpt : (Σ g,Fin (k g)) ≃ Fin q),
    ∃ p : Fin q → ℕ, (∀ i,p i≤1) ∧
    let SN := fun i => S (e.symm i)
    let H := ∑ g,SN g/2
    let d : Fin m → ℤ := fun g => (SN g/2:ℕ) -
      (∑ i,if depthName e k dpt i=g then (PieceBaseline.lower H i:ℤ) else 0)
    100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤(H/q:ℕ) ∧
    Nonempty (CorrectedComparableBaseline (depthName e k dpt) H p SN d) := by
  classical
  have he : (Finset.univ : Finset E).Nonempty :=
    ⟨e.symm ⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨a,_,hmax⟩ := Finset.exists_max_image Finset.univ S he
  have hhi : ∀ g,S g≤S a := fun g => hmax g (Finset.mem_univ g)
  have hval : maxGroupSize S=S a := by
    apply le_antisymm
    · exact Finset.sup_le (fun g _ => hhi g)
    · exact Finset.le_sup (f:=S) (Finset.mem_univ a)
  apply exists_named_flexible_allocation e hm R hR S a
  · simpa [hval] using hcomp
  · exact hhi
  · simpa [hval] using hlarge

/-- Compact order-dependent allocation data used after a graceful quotient has
fixed the physical depths. Every width and error is numerical, with exact totals. -/
structure DepthAllocation {E : Type} {m q : ℕ} (e : E ≃ Fin m)
    (k : E → ℕ) (S : E → ℕ) (dpt : (Σ g,Fin (k g)) ≃ Fin q) where
  parity : Fin q → ℕ
  parity_le : ∀ i,parity i≤1
  correction : CorrectedComparableBaseline (depthName e k dpt)
    (∑ g,S (e.symm g)/2) parity (fun g => S (e.symm g))
    (fun g => (S (e.symm g)/2:ℕ) -
      (∑ i,if depthName e k dpt i=g then
        (PieceBaseline.lower (∑ g,S (e.symm g)/2) i:ℤ) else 0))
  budget : 100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*
    (∑ g,|((S (e.symm g)/2:ℕ):ℝ)-
      (∑ i,if depthName e k dpt i=g then
        (PieceBaseline.lower (∑ g,S (e.symm g)/2) i:ℝ) else 0)|)≤
      ((∑ g,S (e.symm g)/2)/q:ℕ)

end ExactPath.ComparableContraction
