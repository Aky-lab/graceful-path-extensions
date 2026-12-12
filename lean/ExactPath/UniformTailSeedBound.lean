import ExactPath.UniformTailSeed
import ExactPath.RootedTailTheorem

/-! Unconditional computable seed-order bound for bounded finite rooted trees. -/
namespace ExactPath
namespace UniformTailSeed

/-- The finite-family termination obligation is discharged by the graph theorem. -/
theorem allSeedsExist (b : ℕ) : SeedsExist b :=
  fun c ht => exists_alpha_tail_seed (graph c) c.2.2 ht

/-- A computable version of the uniform constant `c(b)`: it bounds the order
of both parity-adjusted alpha seeds, and is at least the core-size bound `b`. -/
def c (b : ℕ) : ℕ := seedOrderBound b (allSeedsExist b)

theorem le_c (b : ℕ) : b ≤ c b := le_seedOrderBound b _

/-- Every rooted finite tree of order at most `b` has positive odd and even
stubs whose resulting actual alpha graphs both have order at most `c b`. -/
theorem c_spec {V : Type*} [Fintype V] (b : ℕ) (G : SimpleGraph V) (r : V)
    (hcard : Fintype.card V ≤ b) (hG : G.IsTree) :
    ∃ t, Fintype.card V + (2*t+2) ≤ c b ∧
      Alpha (pendantGraph G r (2*t+1)) ∧ Alpha (pendantGraph G r (2*t+2)) := by
  classical
  exact bounded_parity (allSeedsExist b) G r hcard hG

/-- Stub length and resulting order are both explicit. Choose `p=0` for odd
and `p=1` for even; no vertices of the old graph are replaced. -/
theorem c_parity {V : Type*} [Fintype V] (b : ℕ) (G : SimpleGraph V) (r : V)
    (hcard : Fintype.card V ≤ b) (hG : G.IsTree) (p : Fin 2) :
    ∃ l, 0 < l ∧ l % 2 = (p.val+1) % 2 ∧
      Fintype.card (V ⊕ Fin l) ≤ c b ∧ Alpha (pendantGraph G r l) := by
  obtain ⟨t, hb, ho, he⟩ := c_spec b G r hcard hG
  fin_cases p
  · refine ⟨2*t+1, by omega, by simp [Nat.add_mod], ?_, ho⟩
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · refine ⟨2*t+2, by omega, by simp, ?_, he⟩
    simpa only [Fintype.card_sum, Fintype.card_fin] using hb

end UniformTailSeed
end ExactPath
