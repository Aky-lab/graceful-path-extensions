import ExactPath.ComparableSizeFlexible

namespace ExactPath
open scoped BigOperators
open SparseSizeCorrection

/-- A sparse correction pays only for the incidences of its nonzero entries. -/
theorem sparse_weighted_cost_bound (n L s : ℕ) (w : ℕ → ℕ) (a : ℕ → ℤ) (C : ℤ)
    (hC : 0≤C) (hw : ∀ i,w i≤L) (ha : ∀ i,|a i|≤C)
    (hs : ((Finset.range n).filter (fun i => a i≠0)).card≤s) :
    (∑ i∈Finset.range n,(w i:ℤ)*|a i|)≤(L:ℤ)*s*C := by
  classical
  let F := (Finset.range n).filter (fun i => a i≠0)
  have he : (∑ i∈Finset.range n,(w i:ℤ)*|a i|)=∑ i∈F,(w i:ℤ)*|a i| := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hz : a i=0 := by simpa only [Finset.mem_filter,hi,true_and,not_not] using hn
    simp [hz]
  rw [he]
  calc
    _ ≤ ∑ _i∈F,(L:ℤ)*C := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (by exact_mod_cast hw i) (ha i) (abs_nonneg _) (Nat.cast_nonneg L)
    _ = (F.card:ℤ)*((L:ℤ)*C) := by simp
    _ ≤ (s:ℤ)*((L:ℤ)*C) := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = _ := by ring

/-- Total extra bridge-margin cost of the actual sparse correction. The weights
count incidences along a route: starts and pieces have at most `2m` incidences,
while each vacancy is used at most once. These are precisely the combinatorial
facts the graph layer must supply. -/
theorem CorrectedComparableBaseline.incidence_drift_bound
    {m q : ℕ} {name : Fin q → Fin m} {H : ℕ} {p : Fin q → ℕ}
    {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d)
    (startUse pieceUse vacancyUse : ℕ → ℕ)
    (hs : ∀ i,startUse i≤2*m) (hp : ∀ i,pieceUse i≤2*m)
    (hv : ∀ i,vacancyUse i≤1) :
    (∑ i∈Finset.range (2*q),(startUse i:ℤ)*|blockStartChange r.c q i|)+
    (∑ i∈Finset.range q,(pieceUse i:ℤ)*|widthChange r.c i|)+
    (∑ i∈Finset.range q,(vacancyUse i:ℤ)*|suffixChange r.c q i|)
      ≤16*((m:ℤ)+1)^2*(∑ g,|d g|) := by
  let D : ℤ := ∑ g,|d g|
  have hD : 0≤D := Finset.sum_nonneg (fun g _ => abs_nonneg _)
  have hstart := sparse_weighted_cost_bound (2*q) (2*m) (2*(m-1)) startUse
    (blockStartChange r.c q) D hD hs r.start_bound r.start_card
  have hpiece := sparse_weighted_cost_bound q (2*m) (2*(m-1)) pieceUse
    (widthChange r.c) (2*D) (by positivity) hp r.width_bound r.change_card
  have hvac := sparse_weighted_cost_bound q 1 (m-1) vacancyUse
    (suffixChange r.c q) (2*D) (by positivity) hv r.suffix_bound r.suffix_card
  have hsle : ((m-1:ℕ):ℤ)≤(m:ℤ) := by exact_mod_cast Nat.sub_le m 1
  have hspos : (0:ℤ)≤(m-1:ℕ) := Nat.cast_nonneg _
  have hmpos : (0:ℤ)≤m := Nat.cast_nonneg _
  have hcoeff : (12*(m:ℤ)+2)*(m-1:ℕ)≤16*((m:ℤ)+1)^2 := by
    have hh := mul_le_mul_of_nonneg_left hsle (show 0≤12*(m:ℤ)+2 by omega)
    nlinarith [sq_nonneg (m:ℤ)]
  have hfinal := mul_le_mul_of_nonneg_right hcoeff hD
  push_cast at hstart hpiece hvac
  dsimp [D] at *
  nlinarith

/-- The same route budget written with literal physical prefix and vacancy
suffix sums, rather than their boundary-potential abbreviations. -/
theorem CorrectedComparableBaseline.literal_incidence_drift_bound
    {m q : ℕ} {name : Fin q → Fin m} {H : ℕ} {p : Fin q → ℕ}
    {S : Fin m → ℕ} {d : Fin m → ℤ}
    (r : CorrectedComparableBaseline name H p S d)
    (startUse pieceUse vacancyUse : ℕ → ℕ)
    (hs : ∀ i,startUse i≤2*m) (hp : ∀ i,pieceUse i≤2*m)
    (hv : ∀ i,vacancyUse i≤1) :
    (∑ i∈Finset.range (2*q),(startUse i:ℤ)*|((physicalChanges r.c q).take i).sum|)+
    (∑ i∈Finset.range q,(pieceUse i:ℤ)*|widthChange r.c i|)+
    (∑ i∈Finset.range q,(vacancyUse i:ℤ)*|2*((depthChanges r.c q).drop i).sum|)
      ≤16*((m:ℤ)+1)^2*(∑ g,|d g|) := by
  have he : (∑ i∈Finset.range (2*q),(startUse i:ℤ)*|((physicalChanges r.c q).take i).sum|)=
      ∑ i∈Finset.range (2*q),(startUse i:ℤ)*|blockStartChange r.c q i| := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [physical_prefix_eq r.c q i r.boundary_zero r.boundary_end
      (Nat.le_of_lt (Finset.mem_range.mp hi))]
  have hvac : (∑ i∈Finset.range q,(vacancyUse i:ℤ)*|2*((depthChanges r.c q).drop i).sum|)=
      ∑ i∈Finset.range q,(vacancyUse i:ℤ)*|suffixChange r.c q i| := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [literal_suffix_eq r.c q i (Nat.le_of_lt (Finset.mem_range.mp hi))]
  rw [he,hvac]
  exact r.incidence_drift_bound startUse pieceUse vacancyUse hs hp hv

/-- The paper's quarter-width root and total drift stay strictly inside the
final bands and away from their midpoint under the sufficient inequality. -/
theorem comparable_corrected_margin_window (m q W w : ℕ) (D : ℤ)
    (hD : 0≤D)
    (hlarge : 100*((q:ℤ)+1)^2+200*((m:ℤ)+1)^2*D≤W)
    (hwidth : (W:ℤ)-2*D≤w) :
    let B : ℤ := 6*(q:ℤ)^2+16*((m:ℤ)+1)^2*D
    0<((W/4:ℕ):ℤ)-B ∧
      2*(((W/4:ℕ):ℤ)+B)<(w:ℤ)-1 := by
  dsimp only
  have hm : (1:ℤ)≤((m:ℤ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℤ) m]
  have hprod := mul_le_mul_of_nonneg_right hm hD
  have hstrong :
      8*(6*(q:ℤ)^2+16*((m:ℤ)+1)^2*D)+16+4*D≤(W:ℤ) := by
    nlinarith [sq_nonneg (q:ℤ),Nat.cast_nonneg (α:=ℤ) q]
  have hB : 0≤6*(q:ℤ)^2+16*((m:ℤ)+1)^2*D := by positivity
  have hdiv : (W:ℤ)=4*((W/4:ℕ):ℤ)+(W%4:ℕ) := by omega
  have hmod : (W%4:ℕ)<4 := Nat.mod_lt W (by omega)
  omega

/-- The minimum corrected width supports the same total budget, including the
constant reserve required by the nonuniform propagation engine. -/
theorem comparable_corrected_budget_reserve_real (m q W D : ℝ)
    (hm : 0≤m) (hq : 0≤q) (hD : 0≤D)
    (hlarge : 100*(q+1)^2+200*(m+1)^2*D≤W) :
    8*(6*q^2+16*(m+1)^2*D)+16≤W-2*D := by
  have hm1 : 1≤(m+1)^2 := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hm1 hD
  nlinarith [sq_nonneg q]

/-- Natural subtraction is exact in the required reserve inequality. -/
theorem comparable_corrected_budget_reserve (m q W D : ℕ)
    (hlarge : 100*(q+1)^2+200*(m+1)^2*D≤W) :
    8*(6*q^2+16*(m+1)^2*D)+16≤W-2*D := by
  have hreal : 100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(D:ℝ)≤W := by exact_mod_cast hlarge
  have hr := comparable_corrected_budget_reserve_real (m:ℝ) (q:ℝ) (W:ℝ) (D:ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hreal
  have hh : 8*(6*q^2+16*(m+1)^2*D)+16+2*D≤W := by
    have hh' : 8*(6*(q:ℝ)^2+16*((m:ℝ)+1)^2*(D:ℝ))+16+2*(D:ℝ)≤W := by linarith
    exact_mod_cast hh'
  omega

end ExactPath
