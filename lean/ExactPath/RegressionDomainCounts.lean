import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.NormNum

/-! Exact finite input-domain counts from the manuscript regression reports.
These count actual multisets of named requests, not permutations of requests. -/
namespace ExactPath.RegressionClaims

/-- The Euler regression chooses core order 2–7, half-path order 1–4,
request multiplicity 1–4, and a multiset of named parents. -/
abbrev EulerInputs := Σ n : Fin 6, Fin 4 × Σ k : Fin 4, Sym (Fin (n.val+2)) (k.val+1)

theorem euler_inputs_card : Fintype.card EulerInputs = 3120 := by
  unfold EulerInputs
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Sym.card_sym_eq_choose]
  norm_num [Fin.sum_univ_succ]
  decide

/-- A short-cone six-arm input is recorded by its two least widths and
an unordered four-element tail. The offset tail alphabet imposes both the
upper bound 18 and strict largest < first + second condition. -/
abbrev SixArmInputs := Σ a : Fin 17, Σ b : Fin (17-a.val),
  Sym (Fin (min (a.val+2) (17-a.val-b.val))) 4

theorem six_arm_inputs_card : Fintype.card SixArmInputs = 10707 := by
  unfold SixArmInputs
  simp only [Fintype.card_sigma, Sym.card_sym_eq_choose, Fintype.card_fin]
  norm_num [Fin.sum_univ_succ]
  decide

end ExactPath.RegressionClaims
