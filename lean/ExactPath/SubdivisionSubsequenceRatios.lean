import ExactPath.SubdivisionSubsequence
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic

/-! Compact normalized-ratio extraction for a fixed finite site set.
The major/minor partition is numerical and supplies no graph-lifting theorem. -/
namespace ExactPath.SubdivisionSubsequence
open Filter Topology

/-- A coordinate's proportion of the total subdivision length. -/
noncomputable def ratio {I : Type*} [Fintype I] (x : I → ℕ) (i : I) : ℝ :=
  (x i : ℝ) / (∑ j, x j : ℕ)

theorem ratio_nonneg {I : Type*} [Fintype I] (x : I → ℕ) (i : I) :
    0 ≤ ratio x i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ratio_le_one {I : Type*} [Fintype I] (x : I → ℕ) (i : I) :
    ratio x i ≤ 1 := by
  unfold ratio
  by_cases h : ∑ j, x j = 0
  · simp [h]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)

theorem sum_ratios {I : Type*} [Fintype I] (x : I → ℕ) (h : ∑ i, x i ≠ 0) :
    ∑ i, ratio x i = 1 := by
  simp only [ratio, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_self (by exact_mod_cast h)

/-- Compactness gives a single strict subsequence on which all normalized
coordinates converge. No convergence hypothesis is supplied by the caller. -/
theorem ratio_subsequence {I : Type*} [Fintype I] (x : ℕ → I → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r : I → ℝ,
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧
      ∀ i, Tendsto (fun n => ratio (x (φ n)) i) atTop (𝓝 (r i)) := by
  have hc : IsCompact (Set.Icc (0 : I → ℝ) 1) := isCompact_Icc
  obtain ⟨r, hr, φ, hφ, ht⟩ := hc.tendsto_subseq (x := fun n => ratio (x n))
    (fun n => ⟨fun i => ratio_nonneg (x n) i, fun i => ratio_le_one (x n) i⟩)
  exact ⟨φ, hφ, r, fun i => ⟨hr.1 i, hr.2 i⟩, tendsto_pi_nhds.mp ht⟩

/-- When the total diverges, every normalized limit lies on the unit simplex. -/
theorem sum_ratio_limits {I : Type*} [Fintype I] {x : ℕ → I → ℕ} {r : I → ℝ}
    (ht : Tendsto (fun n => ∑ i, x n i) atTop atTop)
    (hr : ∀ i, Tendsto (fun n => ratio (x n) i) atTop (𝓝 (r i))) :
    ∑ i, r i = 1 := by
  have hs : Tendsto (fun n => ∑ i, ratio (x n) i) atTop (𝓝 (∑ i, r i)) :=
    tendsto_finsetSum _ (fun i _ => hr i)
  have he : ∀ᶠ n in atTop, ∑ i, ratio (x n) i = 1 := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    exact sum_ratios (x n) (by omega)
  exact tendsto_nhds_unique hs (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

/-- At least one major coordinate has positive limiting proportion. -/
theorem exists_positive_ratio_limit {I : Type*} [Fintype I] {r : I → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) : ∃ i, 0 < r i := by
  by_contra! h
  have hz : ∀ i, r i = 0 := fun i => le_antisymm (h i) (hr i)
  simp [hz] at hs

/-- The sum of all zero-limit coordinates is sublinear in the total,
expressed as convergence of its normalized size to zero. -/
theorem minor_sum_ratio_tendsto_zero {I : Type*} [Fintype I] {x : ℕ → I → ℕ}
    {r : I → ℝ} (hr : ∀ i, Tendsto (fun n => ratio (x n) i) atTop (𝓝 (r i))) :
    Tendsto (fun n => (∑ i ∈ Finset.univ.filter (fun i => r i = 0), (x n i : ℝ)) /
      (∑ i, x n i : ℕ)) atTop (𝓝 0) := by
  classical
  have h := tendsto_finsetSum (Finset.univ.filter (fun i => r i = 0))
    (fun i _ => hr i)
  have hz : (∑ i ∈ Finset.univ.filter (fun i => r i = 0), r i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  simpa only [ratio, ← Finset.sum_div, hz] using h

/-- Quantified sublinearity: every positive relative error eventually absorbs
the total size of all minor coordinates. -/
theorem minor_sum_eventually_lt {I : Type*} [Fintype I] {x : ℕ → I → ℕ}
    {r : I → ℝ} (ht : Tendsto (fun n => ∑ i, x n i) atTop atTop)
    (hr : ∀ i, Tendsto (fun n => ratio (x n) i) atTop (𝓝 (r i)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∑ i ∈ Finset.univ.filter (fun i => r i = 0), (x n i : ℝ)) <
        ε * (∑ i, x n i : ℕ) := by
  classical
  have hm := (minor_sum_ratio_tendsto_zero hr).eventually (gt_mem_nhds hε)
  filter_upwards [hm, ht.eventually (eventually_ge_atTop 1)] with n hn hp
  exact (div_lt_iff₀ (show (0 : ℝ) < (∑ i, x n i : ℕ) by exact_mod_cast hp)).mp hn

/-- A fixed core or stub overhead is absorbed together with all minor lengths.
The overhead is any fixed real constant; no hidden big-O constant is assumed. -/
theorem minor_sum_add_constant_eventually_lt {I : Type*} [Fintype I]
    {x : ℕ → I → ℕ} {r : I → ℝ}
    (ht : Tendsto (fun n => ∑ i, x n i) atTop atTop)
    (hr : ∀ i, Tendsto (fun n => ratio (x n) i) atTop (𝓝 (r i)))
    (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∑ i ∈ Finset.univ.filter (fun i => r i = 0), (x n i : ℝ)) + C <
        ε * (∑ i, x n i : ℕ) := by
  classical
  have hc := (tendsto_const_div_atTop_nhds_zero_nat C).comp ht
  have hm := (minor_sum_ratio_tendsto_zero hr).add hc
  simp only [Function.comp_apply, ← add_div, add_zero] at hm
  filter_upwards [hm.eventually (gt_mem_nhds hε),
    ht.eventually (eventually_ge_atTop 1)] with n hn hp
  exact (div_lt_iff₀ (show (0 : ℝ) < (∑ i, x n i : ℕ) by exact_mod_cast hp)).mp hn

/-- A fixed coordinate is minor when the total tends to infinity. -/
theorem fixed_coordinate_ratio_zero {I : Type*} [Fintype I] {x : ℕ → I → ℕ}
    (ht : Tendsto (fun n => ∑ i, x n i) atTop atTop) (i : I)
    (hi : ∀ n, x n i = x 0 i) :
    Tendsto (fun n => ratio (x n) i) atTop (𝓝 0) := by
  simpa only [ratio, hi] using
    (tendsto_const_div_atTop_nhds_zero_nat (x 0 i : ℝ)).comp ht

/-- The complete numerical extraction from an infinite exceptional set.
Finite decorations, exact fixed coordinates, divergent coordinates, and
simplex limits all hold simultaneously on the same bad sequence. -/
theorem infinite_set_normalized_extraction {I C : Type*} [Fintype I] [Finite C]
    (B : Set (I → ℕ)) (hB : B.Infinite) (c : (I → ℕ) → C) :
    ∃ (x : ℕ → I → ℕ) (r : I → ℝ),
      Function.Injective x ∧ (∀ n, x n ∈ B) ∧
      (∃ a, ∀ n, c (x n) = a) ∧
      (∀ i, (∀ n, x n i = x 0 i) ∨ Tendsto (fun n => x n i) atTop atTop) ∧
      (∃ i, Tendsto (fun n => x n i) atTop atTop) ∧
      Tendsto (fun n => ∑ i, x n i) atTop atTop ∧
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧ (∑ i, r i = 1) ∧
      (∃ i, 0 < r i) ∧
      (∀ i, Tendsto (fun n => ratio (x n) i) atTop (𝓝 (r i))) := by
  obtain ⟨y, hy, hb, hc, hs, hd, ht⟩ := infinite_set_extraction B hB c
  obtain ⟨φ, hφ, r, hr, hl⟩ := ratio_subsequence y
  have ht' : Tendsto (fun n => ∑ i, y (φ n) i) atTop atTop := ht.comp hφ.tendsto_atTop
  have hsum := sum_ratio_limits ht' hl
  refine ⟨fun n => y (φ n), r, hy.comp hφ.injective, fun n => hb (φ n), ?_, ?_, ?_,
    ht', hr, hsum, exists_positive_ratio_limit (fun i => (hr i).1) hsum, hl⟩
  · obtain ⟨a, ha⟩ := hc
    exact ⟨a, fun n => ha (φ n)⟩
  · intro i
    rcases hs i with hfix | hdiv
    · exact Or.inl (fun n => (hfix (φ n)).trans (hfix (φ 0)).symm)
    · exact Or.inr (hdiv.comp hφ.tendsto_atTop)
  · obtain ⟨i, hi⟩ := hd
    exact ⟨i, hi.comp hφ.tendsto_atTop⟩

/-- Positive limiting proportions cannot belong to a fixed coordinate. -/
theorem positive_limit_coordinate_diverges {I : Type*} [Fintype I]
    {x : ℕ → I → ℕ} {r : I → ℝ}
    (ht : Tendsto (fun n => ∑ i, x n i) atTop atTop)
    (hs : ∀ i, (∀ n, x n i = x 0 i) ∨ Tendsto (fun n => x n i) atTop atTop)
    (hr : ∀ i, Tendsto (fun n => ratio (x n) i) atTop (𝓝 (r i)))
    {i : I} (hi : 0 < r i) : Tendsto (fun n => x n i) atTop atTop := by
  rcases hs i with hf | hd
  · have he := tendsto_nhds_unique (hr i) (fixed_coordinate_ratio_zero ht i hf)
    exact False.elim (by linarith)
  · exact hd

end ExactPath.SubdivisionSubsequence
