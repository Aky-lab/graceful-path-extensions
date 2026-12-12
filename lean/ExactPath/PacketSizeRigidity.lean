import ExactPath.IntervalPalette

/-! Exact arithmetic rigidity of the noncrossing palette after a packet insertion.
The predicate `F` records the inner packet's noncrossing lengths. -/
namespace ExactPath.IntervalPalette

def MixedPalette (F : ℕ → Prop) (k s d : ℕ) : Prop := F d ∨ InPrefix k s d

theorem mixed_prefix_divides {F : ℕ → Prop} {k s k' t : ℕ}
    (hs : 1 ≤ s)
    (heq : ∀ d, MixedPalette F k s d ↔ InPrefix k' t d) : k' ∣ k := by
  obtain ⟨j, _, _, hj⟩ := (heq k).mp (Or.inr ⟨1, by omega, hs, by simp⟩)
  exact ⟨j, by simpa [Nat.mul_comm] using hj⟩

/-- Two retained multiples prohibit changing the next packet size; all internal
noncrossing lengths must disappear as well. No graph hypothesis is hidden here. -/
theorem mixed_prefix_rigid {F : ℕ → Prop} {k s k' t : ℕ}
    (hk : 2 ≤ k) (hk' : 2 ≤ k') (hs : 2 ≤ s)
    (hF : ∀ d, F d → 1 ≤ d ∧ d < k)
    (heq : ∀ d, MixedPalette F k s d ↔ InPrefix k' t d) :
    k' = k ∧ ∀ d, ¬F d := by
  have hdiv := mixed_prefix_divides (by omega : 1 ≤ s) heq
  have hle : k' ≤ k := Nat.le_of_dvd (by omega) hdiv
  have hsame : k' = k := by
    by_contra hne
    have hlt : k' < k := by omega
    obtain ⟨j, hj, hjt, htwo⟩ := (heq (2*k)).mp
      (Or.inr ⟨2, by omega, hs, rfl⟩)
    obtain ⟨a, ha⟩ := hdiv
    have hap : 1 ≤ a := by nlinarith
    have haj : a + 1 ≤ j := by nlinarith
    have hmid : InPrefix k' t (k + k') :=
      ⟨a+1, by omega, by omega, by nlinarith⟩
    rcases (heq (k+k')).mpr hmid with hf | ⟨q, hq, _, he⟩
    · have := hF _ hf; omega
    · have hq2 : 2 ≤ q := by nlinarith
      nlinarith
  refine ⟨hsame, ?_⟩
  intro d hd
  have hl := prefix_lower ((heq d).mp (Or.inl hd))
  have := hF d hd
  omega

/-- With just one retained multiple, a genuine decrease is to a divisor and
creates at least two noncrossing multiples for the next stage. -/
theorem mixed_single_prefix_decrease {F : ℕ → Prop} {k k' t : ℕ}
    (_hk' : 2 ≤ k') (hdec : k' < k)
    (heq : ∀ d, MixedPalette F k 1 d ↔ InPrefix k' t d) :
    k' ∣ k ∧ 2 ≤ t := by
  refine ⟨mixed_prefix_divides (by omega) heq, ?_⟩
  obtain ⟨j, hj, hjt, he⟩ := (heq k).mp (Or.inr ⟨1, by omega, by omega, by simp⟩)
  have : 2 ≤ j := by nlinarith
  omega

end ExactPath.IntervalPalette
