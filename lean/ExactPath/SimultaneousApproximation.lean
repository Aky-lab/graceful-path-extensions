import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Simultaneous integral approximation with genuinely unbounded common scales.
The compact fractional-part argument also covers rational vectors. -/
namespace ExactPath

/-- All coordinates are approximated at the same arbitrarily large scale.
Equal input coordinates produce equal integral coordinates. -/
theorem exists_large_simultaneous_int_approximation
    {ι : Type*} [Fintype ι] (v : ι → ℝ) (ε : ℝ) (hε : 0 < ε) (B : ℕ) :
    ∃ D : ℕ, B < D ∧ ∃ z : ι → ℤ,
      (∀ i, |(z i : ℝ) - (D : ℝ) * v i| < ε) ∧
      (∀ i j, v i = v j → z i = z j) := by
  let f : ℕ → ι → ℝ := fun n i => Int.fract ((n : ℝ) * v i)
  have hf : ∀ n, f n ∈ Set.Icc (0 : ι → ℝ) 1 := by
    intro n
    exact ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩
  obtain ⟨a, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hf
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  let m := B + 1 + N
  have hNm : N ≤ m := by dsimp [m]; omega
  have hgap : B < φ m - φ N := by
    have := hφ.add_le_nat (B + 1) N
    dsimp [m] at *
    omega
  have hord : φ N ≤ φ m := hφ.monotone hNm
  refine ⟨φ m - φ N, hgap,
    fun i => ⌊(φ m : ℝ) * v i⌋ - ⌊(φ N : ℝ) * v i⌋, ?_, ?_⟩
  · intro i
    have hi := (dist_pi_lt_iff hε).mp (hN m hNm N le_rfl) i
    simp only [Function.comp_apply, Real.dist_eq] at hi
    rw [Int.cast_sub, Nat.cast_sub hord]
    have heq : (⌊(φ m : ℝ) * v i⌋ : ℝ) - ↑⌊(φ N : ℝ) * v i⌋ -
        ((φ m : ℝ) - φ N) * v i = -(f (φ m) i - f (φ N) i) := by
      simp only [f, Int.fract]
      ring
    rw [heq, abs_neg]
    exact hi
  · intro i j hij
    simp only [hij]

/-- Positive vectors admit even natural approximants above any prescribed
coordinate threshold, at arbitrarily large positive common scales. -/
theorem exists_large_simultaneous_even_approximation
    {ι : Type*} [Fintype ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (ε : ℝ) (hε : 0 < ε) (B K : ℕ) :
    ∃ D : ℕ, B < D ∧ ∃ k : ι → ℕ,
      (∀ i, K ≤ k i) ∧ (∀ i, Even (k i)) ∧
      (∀ i, |(k i : ℝ) - (D : ℝ) * v i| < ε) ∧
      (∀ i j, v i = v j → k i = k j) := by
  classical
  choose b hb using fun i => exists_nat_gt (((K : ℝ) + ε) / v i)
  obtain ⟨D, hD, z, hz, heq⟩ := exists_large_simultaneous_int_approximation
    (fun i => v i / 2) (ε / 2) (by positivity) (max B (Finset.univ.sup b))
  have hDlarge (i : ι) : (K : ℝ) + ε < (D : ℝ) * v i := by
    have hbi : b i < D := lt_of_le_of_lt
      (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)) hD
    have hreal : ((K : ℝ) + ε) / v i < (D : ℝ) :=
      lt_trans (hb i) (by exact_mod_cast hbi)
    exact (div_lt_iff₀ (hv i)).mp hreal
  have hzbound (i : ι) : (K : ℝ) < 2 * (z i : ℝ) := by
    have h := (abs_lt.mp (hz i)).1
    have hlarge := hDlarge i
    nlinarith
  have hznonneg (i : ι) : 0 ≤ z i := by
    have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hzr : (0 : ℝ) ≤ (z i : ℝ) := by linarith [hzbound i]
    exact_mod_cast hzr
  have hzcast (i : ι) : ((z i).toNat : ℝ) = (z i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (hznonneg i)
  refine ⟨D, lt_of_le_of_lt (le_max_left _ _) hD, fun i => 2 * (z i).toNat,
    ?_, ?_, ?_, ?_⟩
  · intro i
    have h := hzbound i
    rw [← hzcast i] at h
    exact_mod_cast h.le
  · intro i
    exact even_two_mul _
  · intro i
    simp only [Nat.cast_mul, Nat.cast_ofNat, hzcast]
    have h := hz i
    rw [abs_lt] at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  · intro i j hij
    exact congrArg (fun a : ℤ => 2 * a.toNat) (heq i j (by simp only [hij]))

/-- A single explicit natural threshold makes every member of a finite positive
family dominate a prescribed additive error. This is the large-scale step used
to preserve finitely many strict inequalities under bounded perturbations. -/
theorem exists_common_scale_threshold
    {ι : Type*} [Fintype ι] (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i)
    (error : ι → ℝ) :
    ∃ B : ℕ, ∀ D : ℕ, B < D → ∀ i, error i < (D : ℝ) * gap i := by
  classical
  choose b hb using fun i => exists_nat_gt (error i / gap i)
  refine ⟨Finset.univ.sup b, ?_⟩
  intro D hD i
  have hbi : b i < D := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hD
  apply (div_lt_iff₀ (hgap i)).mp
  exact lt_trans (hb i) (by exact_mod_cast hbi)

/-- Simultaneous even approximation while all requested finite strict margins
remain larger than their additive error bounds. -/
theorem exists_large_simultaneous_even_approximation_with_margins
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (ε : ℝ) (hε : 0 < ε) (B K : ℕ)
    (gap : κ → ℝ) (hgap : ∀ j, 0 < gap j) (error : κ → ℝ) :
    ∃ D : ℕ, B < D ∧ (∀ j, error j < (D : ℝ) * gap j) ∧ ∃ k : ι → ℕ,
      (∀ i, K ≤ k i) ∧ (∀ i, Even (k i)) ∧
      (∀ i, |(k i : ℝ) - (D : ℝ) * v i| < ε) ∧
      (∀ i j, v i = v j → k i = k j) := by
  obtain ⟨C, hC⟩ := exists_common_scale_threshold gap hgap error
  obtain ⟨D, hD, k, hk⟩ :=
    exists_large_simultaneous_even_approximation v hv ε hε (max B C) K
  exact ⟨D, lt_of_le_of_lt (le_max_left _ _) hD,
    hC D (lt_of_le_of_lt (le_max_right _ _) hD), k, hk⟩

end ExactPath
