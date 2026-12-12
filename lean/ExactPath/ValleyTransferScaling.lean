import ExactPath.ValleyTransferDiscrete

namespace ExactPath

/-- The positive-real valley shape, before choosing an integer quotient. -/
inductive RealValleyWidths : ℝ → List ℝ → Prop
  | rising (h : ℝ) (hs : List ℝ) (hm : List.Pairwise (· ≤ ·) (h :: hs)) :
      RealValleyWidths h hs
  | descending {h k : ℝ} {ks : List ℝ} (hk : k ≤ h)
      (tail : RealValleyWidths k ks) : RealValleyWidths h (k :: ks)

/-- Any monotone integer rounding map preserves the valley exactly, even
when adjacent real lengths coincide. -/
theorem RealValleyWidths.round (h : ℝ) (hs : List ℝ) (hv : RealValleyWidths h hs)
    (f : ℝ → ℕ) (hf : Monotone f) : ValleyHalfWidths (f h) (hs.map f) := by
  induction hv with
  | rising h hs hm =>
    apply ValleyHalfWidths.rising
    exact List.pairwise_map.mpr (hm.imp (fun hab => hf hab))
  | descending hk hv ih => exact ValleyHalfWidths.descending (hf hk) ih

/-- Nearest-integer half-widths preserve every real valley at every scale. -/
theorem RealValleyWidths.round_scaled (h : ℝ) (hs : List ℝ)
    (hv : RealValleyWidths h hs) (D : ℕ) :
    ValleyHalfWidths (⌊(D:ℝ)*h+1/2⌋₊) (hs.map (fun x => ⌊(D:ℝ)*x+1/2⌋₊)) := by
  apply hv.round h hs
  intro a b hab
  apply Nat.floor_mono
  have hh := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg D)
  linarith

/-- Every fixed positive real half-width eventually exceeds any fixed
integer margin after scaling and nearest-integer rounding. -/
theorem eventually_large_rounded_half (h : ℝ) (hh : 0 < h) (B : ℕ) :
    ∃ N : ℕ, ∀ D ≥ N, B ≤ ⌊(D:ℝ)*h+1/2⌋₊ := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ)/h)
  refine ⟨N,?_⟩
  intro D hD
  have hd : (N:ℝ) ≤ D := by exact_mod_cast hD
  have hb : (B:ℝ) < (D:ℝ)*h := by
    have hlt : (B:ℝ)/h < D := lt_of_lt_of_le hN hd
    exact (div_lt_iff₀ hh).mp hlt
  exact Nat.le_floor (by linarith)

/-- A single scale threshold works for every arm of a finite positive valley.
It is independent of ratios between its arm lengths. -/
theorem eventually_large_rounded_halves (hs : List ℝ) (hp : ∀ h ∈ hs, 0 < h) (B : ℕ) :
    ∃ N : ℕ, ∀ D ≥ N, ∀ h ∈ hs, B ≤ ⌊(D:ℝ)*h+1/2⌋₊ := by
  induction hs with
  | nil => exact ⟨0,by simp⟩
  | cons h hs ih =>
    obtain ⟨Nh,hNh⟩ := eventually_large_rounded_half h (hp h (by simp)) B
    obtain ⟨Ns,hNs⟩ := ih (fun a ha => hp a (by simp [ha]))
    refine ⟨max Nh Ns,?_⟩
    intro D hD a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hNh D (le_trans (le_max_left _ _) hD)
    · exact hNs D (le_trans (le_max_right _ _) hD) a ha

/-- The right exterior's auxiliary reference can always be the final arm
width, without imposing a new valley assumption. -/
theorem RealValleyWidths.append_last (h : ℝ) (hs : List ℝ)
    (hv : RealValleyWidths h hs) :
    RealValleyWidths h (hs ++ [(h :: hs).getLast (by simp)]) := by
  induction hv with
  | rising h hs hm =>
    apply RealValleyWidths.rising
    change List.Pairwise (· ≤ ·) ((h :: hs) ++ [(h :: hs).getLast (by simp)])
    apply List.pairwise_append.mpr
    refine ⟨hm,by simp,?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact hm.rel_getLast ha
  | @descending h k ks hk hv ih =>
    simpa only [List.cons_append,List.getLast_cons] using RealValleyWidths.descending hk ih

end ExactPath
