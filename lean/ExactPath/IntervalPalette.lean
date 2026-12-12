import Mathlib.Tactic

namespace ExactPath.IntervalPalette

/-- A cut shifts precisely the crossing old differences by the inserted block size. -/
def shift (k : ℕ) (crossing : ℕ → Bool) (d : ℕ) : ℕ :=
  if crossing d then d + k else d

/-- An initial positive-multiple palette, with all individual lengths retained. -/
def InPrefix (k t d : ℕ) : Prop := ∃ j, 1 ≤ j ∧ j ≤ t ∧ d = j * k

theorem prefix_le {k t d : ℕ} (h : InPrefix k t d) : d ≤ t * k := by
  obtain ⟨j, _, hj, rfl⟩ := h
  exact Nat.mul_le_mul_right k hj

/-- Collision-freeness outside the inserted inner palette forces exactly the
initial positive multiples to stay on their original side of the cut. -/
theorem noncrossing_prefix (k n : ℕ) (crossing : ℕ → Bool) (hk : 0 < k)
    (hlower : ∀ d, 1 ≤ d → d ≤ n → k ≤ shift k crossing d)
    (hinj : ∀ d, 1 ≤ d → d ≤ n → ∀ e, 1 ≤ e → e ≤ n →
      shift k crossing d = shift k crossing e → d = e) :
    ∃ t, t * k ≤ n ∧ ∀ d, 1 ≤ d → d ≤ n →
      (crossing d = false ↔ InPrefix k t d) := by
  induction n with
  | zero =>
    exact ⟨0, by omega, fun d hd hn => by omega⟩
  | succ n ih =>
    obtain ⟨t, htk, ht⟩ := ih
      (fun d hd hn => hlower d hd (by omega))
      (fun d hd hn e he hen h => hinj d hd (by omega) e he (by omega) h)
    cases hc : crossing (n + 1) with
    | true =>
      refine ⟨t, by omega, ?_⟩
      intro d hd hdn
      by_cases hdn' : d ≤ n
      · exact ht d hd hdn'
      · have heq : d = n + 1 := by omega
        subst d
        constructor
        · simp [hc]
        · intro hp
          have := prefix_le hp
          omega
    | false =>
      have hkn : k ≤ n + 1 := by
        simpa [shift, hc] using hlower (n + 1) (by omega) (by omega)
      have hnext : n + 1 = (t + 1) * k := by
        by_cases heq : n + 1 = k
        · have ht0 : t = 0 := by
            by_contra ht0
            have ht1 : 1 ≤ t := by omega
            have hmul : k ≤ t * k := by
              simpa using Nat.mul_le_mul_right k ht1
            omega
          simp [ht0, heq]
        · let d := n + 1 - k
          have hd : 1 ≤ d := by dsimp [d]; omega
          have hdn : d ≤ n := by dsimp [d]; omega
          have hdadd : d + k = n + 1 := by dsimp [d]; omega
          have hcd : crossing d = false := by
            cases hcd : crossing d with
            | false => rfl
            | true =>
              have heq := hinj d hd (by omega) (n + 1) (by omega) (by omega)
                (by simp [shift, hcd, hc, hdadd])
              omega
          obtain ⟨j, hj, hjt, hdj⟩ := (ht d hd hdn).mp hcd
          have hjnext : n + 1 = (j + 1) * k := by nlinarith
          have htj : t = j := by
            by_contra hne
            have hle : j + 1 ≤ t := by omega
            have hm := Nat.mul_le_mul_right k hle
            omega
          simpa [htj] using hjnext
      refine ⟨t + 1, by omega, ?_⟩
      intro d hd hdn
      by_cases heq : d = n + 1
      · subst d
        exact ⟨fun _ => ⟨t + 1, by omega, le_rfl, hnext⟩, fun _ => hc⟩
      · have hdn' : d ≤ n := by omega
        constructor
        · intro hcd
          obtain ⟨j, hj, hjt, hdj⟩ := (ht d hd hdn').mp hcd
          exact ⟨j, hj, by omega, hdj⟩
        · rintro ⟨j, hj, hjt, hdj⟩
          have hjt' : j ≤ t := by
            by_contra hle
            have hjlast : j = t + 1 := by omega
            rw [hjlast] at hdj
            omega
          exact (ht d hd hdn').mpr ⟨j, hj, hjt', hdj⟩

theorem prefix_lower {k t d : ℕ} (h : InPrefix k t d) : k ≤ d := by
  obtain ⟨j, hj, _, rfl⟩ := h
  simpa using Nat.mul_le_mul_right k hj

theorem prefix_pred {k t d : ℕ} (hd : 1 ≤ d)
    (h : InPrefix k t (d + k)) : InPrefix k t d := by
  obtain ⟨j, hj, hjt, heq⟩ := h
  have hj2 : 2 ≤ j := by
    by_contra hnot
    have : j = 1 := by omega
    subst j
    simp only [one_mul] at heq
    omega
  refine ⟨j - 1, by omega, by omega, ?_⟩
  have hjsub : j - 1 + 1 = j := by omega
  nlinarith

theorem shift_lower_of_prefix (k n t : ℕ) (crossing : ℕ → Bool)
    (hp : ∀ d, 1 ≤ d → d ≤ n → (crossing d = false ↔ InPrefix k t d))
    {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) : k ≤ shift k crossing d := by
  cases hc : crossing d with
  | false => simpa [shift, hc] using prefix_lower ((hp d hd hdn).mp hc)
  | true => simp [shift, hc]

theorem shift_injective_of_prefix (k n t : ℕ) (crossing : ℕ → Bool)
    (hp : ∀ d, 1 ≤ d → d ≤ n → (crossing d = false ↔ InPrefix k t d))
    {d e : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (he : 1 ≤ e) (hen : e ≤ n)
    (heq : shift k crossing d = shift k crossing e) : d = e := by
  cases hcd : crossing d <;> cases hce : crossing e
  · simpa [shift, hcd, hce] using heq
  · have hde : d = e + k := by simpa [shift, hcd, hce] using heq
    have hp' := (hp d hd hdn).mp hcd
    rw [hde] at hp'
    have := (hp e he hen).mpr (prefix_pred he hp')
    simp [hce] at this
  · have hde : e = d + k := by simpa [shift, hcd, hce] using heq.symm
    have hp' := (hp e he hen).mp hce
    rw [hde] at hp'
    have := (hp d hd hdn).mpr (prefix_pred hd hp')
    simp [hcd] at this
  · simpa [shift, hcd, hce] using heq

theorem shift_ne_missing (k n t : ℕ) (crossing : ℕ → Bool) (hk : 0 < k)
    (hp : ∀ d, 1 ≤ d → d ≤ n → (crossing d = false ↔ InPrefix k t d))
    {d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    shift k crossing d ≠ (t + 1) * k := by
  intro heq
  cases hc : crossing d with
  | false =>
    have hp' := prefix_le ((hp d hd hdn).mp hc)
    simp only [shift, hc, Bool.false_eq_true, ↓reduceIte] at heq
    nlinarith
  | true =>
    have hd' : d = t * k := by simp only [shift, hc, ↓reduceIte] at heq; nlinarith
    have ht : 1 ≤ t := by
      by_contra ht
      have : t = 0 := by omega
      simp [this] at hd'
      omega
    have := (hp d hd hdn).mpr ⟨t, ht, le_rfl, hd'⟩
    simp [hc] at this

/-- The complete arithmetic criterion, including necessity. -/
theorem separated_iff_prefix (k n : ℕ) (crossing : ℕ → Bool) (hk : 0 < k) :
    ((∀ d, 1 ≤ d → d ≤ n → k ≤ shift k crossing d) ∧
      (∀ d, 1 ≤ d → d ≤ n → ∀ e, 1 ≤ e → e ≤ n →
        shift k crossing d = shift k crossing e → d = e)) ↔
    ∃ t, t * k ≤ n ∧ ∀ d, 1 ≤ d → d ≤ n →
      (crossing d = false ↔ InPrefix k t d) := by
  constructor
  · rintro ⟨hl, hi⟩
    exact noncrossing_prefix k n crossing hk hl hi
  · rintro ⟨t, _, hp⟩
    exact ⟨fun d hd hn => shift_lower_of_prefix k n t crossing hp hd hn,
      fun d hd hn e he hen h => shift_injective_of_prefix k n t crossing hp hd hn he hen h⟩

/-- Exact old palette: every length from k to n+k except the one bridge vacancy. -/
theorem image_shift (k n t : ℕ) (crossing : ℕ → Bool) (hk : 0 < k)
    (htk : t * k ≤ n)
    (hp : ∀ d, 1 ≤ d → d ≤ n → (crossing d = false ↔ InPrefix k t d)) :
    (Finset.Icc 1 n).image (shift k crossing) =
      (Finset.Icc k (n + k)).erase ((t + 1) * k) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hd, hdn⟩ := Finset.mem_Icc.mp hd
    apply Finset.mem_erase.mpr
    refine ⟨shift_ne_missing k n t crossing hk hp hd hdn, ?_⟩
    apply Finset.mem_Icc.mpr
    refine ⟨shift_lower_of_prefix k n t crossing hp hd hdn, ?_⟩
    unfold shift
    split <;> omega
  · have hi : Set.InjOn (shift k crossing) (Finset.Icc 1 n : Set ℕ) := by
      intro d hd e he heq
      have hd' := Finset.mem_Icc.mp hd
      have he' := Finset.mem_Icc.mp he
      exact shift_injective_of_prefix k n t crossing hp hd'.1 hd'.2 he'.1 he'.2 heq
    rw [Finset.card_image_of_injOn hi]
    have hm : (t + 1) * k ∈ Finset.Icc k (n + k) := by
      apply Finset.mem_Icc.mpr
      constructor <;> nlinarith
    rw [Finset.card_erase_of_mem hm]
    simp only [Nat.card_Icc]
    omega

end ExactPath.IntervalPalette
