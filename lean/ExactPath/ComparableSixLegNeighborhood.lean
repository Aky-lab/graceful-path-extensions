import ExactPath.ComparableSixLegCertificate
import ExactPath.ComparableSizeCorrected

namespace ExactPath.ComparableSixLeg
open scoped BigOperators

/-- The source's explicit open cone has the required width/error reserve for
its actual rounded baseline, uniformly over the quotient's depth ordering. -/
theorem neighborhood_baseline_sufficient
    (name : Fin 16 → Fin 6) (hn : ∀ j,(∑ i,if name i=j then (1:ℕ) else 0)=counts j)
    (p : Fin 16 → ℕ) (hp : ∀ i,p i≤1) (S : Fin 6 → ℕ)
    (hpar : ∀ j,(∑ i,if name i=j then p i else 0)=S j%2)
    (X : ℝ) (hX : 10000000≤X)
    (herr : ∀ j,|(S j:ℝ)-(counts j:ℝ)*X|≤X/1000000) :
    let H := ∑ j,S j/2
    let d : Fin 6 → ℤ := fun j => (S j/2:ℕ)-
      (∑ i,if name i=j then (PieceBaseline.lower H i:ℤ) else 0)
    (∑ j,d j)=0 ∧
    100*((16:ℝ)+1)^2+200*((6:ℝ)+1)^2*(∑ j,|(d j:ℝ)|)≤(H/16:ℕ) := by
  classical
  dsimp only
  let H := ∑ j,S j/2
  have ht := baseline_total_from_group_parity name p S (by norm_num) hpar
  have htr : (∑ j,(S j:ℝ))=∑ i,(PieceBaseline.size H p i:ℝ) := by exact_mod_cast ht
  have he (j : Fin 6) : |(S j:ℝ)-(∑ i,if name i=j then (1:ℝ) else 0)*X|≤X/1000000 := by
    have hc : (∑ i,if name i=j then (1:ℝ) else 0)=(counts j:ℝ) := by exact_mod_cast hn j
    rw [hc]
    exact herr j
  have hb := baseline_actual_demands name H p (fun j => (S j:ℝ)) X (X/1000000)
    (by norm_num) hp htr he
  dsimp only at hb
  let k : Fin 6 → ℝ := fun j => ∑ i,if name i=j then (1:ℝ) else 0
  have hk : ∀ j,0≤k j := by intro j; dsimp [k]; positivity
  have hsum : ∑ j,k j=16 := by dsimp [k]; rw [Finset.sum_comm]; simp
  have hm := weighted_mean_lower (fun j => (S j:ℝ)) k X (X/1000000) 16
    (by norm_num) hk hsum he
  simp only [Fintype.card_fin] at hm hb
  have hW : (49:ℝ)*X/100≤(H/16:ℕ) := by nlinarith
  refine ⟨baseline_integer_demands_zero name _ p S hpar ht,?_⟩
  rw [(baseline_integer_group_demands name _ p S hpar).2]
  dsimp [H] at *
  norm_num at hb ⊢
  linarith

/-- Exact corrected sizes exist for every labeling-dependent depth order in
this six-leg neighborhood. No small-tree gracefulness conjecture is used. -/
theorem neighborhood_corrected_allocation
    (name : Fin 16 → Fin 6) (hn : ∀ j,(∑ i,if name i=j then (1:ℕ) else 0)=counts j)
    (S : Fin 6 → ℕ) (X : ℝ) (hX : 10000000≤X)
    (herr : ∀ j,|(S j:ℝ)-(counts j:ℝ)*X|≤X/1000000) :
    ∃ p : Fin 16 → ℕ, (∀ i,p i≤1) ∧
    let H := ∑ j,S j/2
    let d : Fin 6 → ℤ := fun j => (S j/2:ℕ)-
      (∑ i,if name i=j then (PieceBaseline.lower H i:ℤ) else 0)
    100*((16:ℝ)+1)^2+200*((6:ℝ)+1)^2*(∑ j,|(d j:ℝ)|)≤(H/16:ℕ) ∧
    Nonempty (CorrectedComparableBaseline name H p S d) := by
  classical
  have hpos : ∀ j,0<counts j := by decide
  have hcover : Function.Surjective name := by
    intro j
    by_contra nh
    have hz : (∑ i,if name i=j then (1:ℕ) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have he : name i≠j := by intro hij; exact nh ⟨i,hij⟩
      simp [he]
    rw [hn] at hz
    exact (Nat.ne_of_gt (hpos j)) hz
  obtain ⟨p,hp,hpar⟩ := PieceBaseline.exists_group_parity name hcover
    (fun j => S j%2) (fun j => by dsimp; omega)
  have hb := neighborhood_baseline_sufficient name hn p hp S hpar X hX herr
  refine ⟨p,hp,hb.2,?_⟩
  apply exists_corrected_comparable_baseline (by norm_num) name hcover
  · exact (baseline_integer_group_demands name _ p S hpar).1
  · exact hb.1
  · exact hb.2

end ExactPath.ComparableSixLeg
