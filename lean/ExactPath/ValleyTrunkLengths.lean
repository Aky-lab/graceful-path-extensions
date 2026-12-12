import ExactPath.ValleyTrunkCoordinates
import ExactPath.ClassIndexChainTrunk

/-! Physical edge sums between computed source-spine junctions. -/
namespace ExactPath.ValleyPattern

/-- Sum each actual source edge once, with no artificial connector padding. -/
def intervalLength {n : ℕ} (length : Fin n → ℕ) (a b : ℕ) : ℕ :=
  ∑ e : Fin n, if a ≤ e.val ∧ e.val < b then length e else 0

@[simp] theorem intervalLength_self {n : ℕ} (length : Fin n → ℕ) (a : ℕ) :
    intervalLength length a a = 0 := by
  simp [intervalLength, show ∀ e : Fin n, ¬ (a ≤ e.val ∧ e.val < a) by omega]

theorem intervalLength_add {n : ℕ} (length : Fin n → ℕ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    intervalLength length a b + intervalLength length b c = intervalLength length a c := by
  rw [intervalLength, intervalLength, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h1 : a ≤ e.val ∧ e.val < b
  · have h2 : ¬(b ≤ e.val ∧ e.val < c) := by omega
    have h3 : a ≤ e.val ∧ e.val < c := by omega
    simp [h1,h2,h3]
  · by_cases h2 : b ≤ e.val ∧ e.val < c
    · have h3 : a ≤ e.val ∧ e.val < c := by omega
      simp [h1,h2,h3]
    · have h3 : ¬(a ≤ e.val ∧ e.val < c) := by omega
      simp [h1,h2,h3]

theorem intervalLength_positive {n : ℕ} (length : Fin n → ℕ)
    (hp : ∀ e, 0 < length e) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    0 < intervalLength length a b := by
  let e : Fin n := ⟨a,by omega⟩
  have he : a ≤ e.val ∧ e.val < b := by dsimp [e]; omega
  have hh := Finset.single_le_sum (f := fun e : Fin n =>
      if a ≤ e.val ∧ e.val < b then length e else 0)
    (fun i (_ : i ∈ Finset.univ) => Nat.zero_le _) (Finset.mem_univ e)
  simp only [if_pos he] at hh
  exact (hp e).trans_le hh

theorem intervalLength_prefix_sub {n : ℕ} (length : Fin n → ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    intervalLength length a b = intervalLength length 0 b - intervalLength length 0 a := by
  have := intervalLength_add length (Nat.zero_le a) hab
  omega

theorem intervalLength_strictMono {n : ℕ} (length : Fin n → ℕ)
    (hp : ∀ e, 0 < length e) :
    StrictMono (fun i : Fin (n+1) => intervalLength length 0 i.val) := by
  intro a b hab
  change intervalLength length 0 a.val < intervalLength length 0 b.val
  have h := intervalLength_positive length hp (show a.val < b.val from hab)
    (by have := b.isLt; omega)
  have hh := intervalLength_add length (Nat.zero_le a.val) (Nat.le_of_lt hab)
  omega

/-- All-even physical source edges yield an even connector, regardless of how
many original degree-two spine vertices it passes through. -/
theorem intervalLength_even {n : ℕ} (length : Fin n → ℕ)
    (he : ∀ e, length e % 2 = 0) (a b : ℕ) :
    intervalLength length a b % 2 = 0 := by
  unfold intervalLength
  rw [Finset.sum_nat_mod]
  have hz : (∑ e : Fin n, (if a ≤ e.val ∧ e.val < b then length e else 0) % 2) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    split_ifs <;> simp [he]
  rw [hz]


end ExactPath.ValleyPattern
