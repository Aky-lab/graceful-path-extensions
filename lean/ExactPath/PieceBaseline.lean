import Mathlib.Tactic
import Mathlib.Data.Fintype.Fin

namespace ExactPath.PieceBaseline
open scoped BigOperators

/-- Extra paired vertices go to distinct pieces, the first `H % q` of them. -/
def extra {q : ℕ} (H : ℕ) (i : Fin q) : ℕ := if i.val < H%q then 1 else 0

def lower {q : ℕ} (H : ℕ) (i : Fin q) : ℕ := H/q + extra H i

def upper {q : ℕ} (H : ℕ) (parity : Fin q → ℕ) (i : Fin q) : ℕ :=
  lower H i + parity i

def size {q : ℕ} (H : ℕ) (parity : Fin q → ℕ) (i : Fin q) : ℕ :=
  lower H i + upper H parity i

theorem extra_sum {q : ℕ} (H : ℕ) (hq : 0<q) :
    ∑ i : Fin q, extra H i = H%q := by
  simp only [extra,← Finset.sum_filter]
  rw [Finset.sum_const,smul_eq_mul,mul_one,Fin.card_filter_val_lt]
  exact min_eq_right (Nat.mod_lt H hq).le

theorem lower_sum {q : ℕ} (H : ℕ) (hq : 0<q) :
    ∑ i : Fin q, lower H i = H := by
  simp only [lower,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,extra_sum H hq]
  exact Nat.div_add_mod H q

/-- The global vertex total is exact, not only bounded up to rounding. -/
theorem total_exact {q : ℕ} (H : ℕ) (parity : Fin q → ℕ) (hq : 0<q) :
    ∑ i : Fin q, size H parity i = 2*H+∑ i, parity i := by
  simp only [size,upper,Finset.sum_add_distrib,lower_sum H hq]
  omega

/-- Every initial band lies in `[W,W+2]`, with `W=H/q`. -/
theorem band_bounds {q : ℕ} (H : ℕ) (parity : Fin q → ℕ)
    (hp : ∀ i, parity i≤1) (i : Fin q) :
    H/q ≤ lower H i ∧ lower H i ≤ H/q+2 ∧
    H/q ≤ upper H parity i ∧ upper H parity i ≤ H/q+2 := by
  have he : extra H i≤1 := by unfold extra; split <;> omega
  have := hp i
  simp only [upper,lower]
  omega

theorem size_parity {q : ℕ} (H : ℕ) (parity : Fin q → ℕ) (i : Fin q) :
    size H parity i % 2 = parity i % 2 := by
  unfold size upper
  omega

/-- At most one vertex separates the two bands, while paired additions preserve
all selected parity bits. -/
theorem band_difference {q : ℕ} (H : ℕ) (parity : Fin q → ℕ) (i : Fin q) :
    upper H parity i - lower H i = parity i := by simp [upper]

/-- Euclidean rounding allocates fewer than one additional pair per piece. -/
theorem paired_additions_lt {q : ℕ} (H : ℕ) (hq : 0<q) :
    ((Finset.univ : Finset (Fin q)).filter (fun i => extra H i=1)).card < q := by
  have hset : ((Finset.univ : Finset (Fin q)).filter (fun i => extra H i=1)) =
      Finset.univ.filter (fun i : Fin q => i.val<H%q) := by
    ext i
    simp [extra]
  rw [hset,Fin.card_filter_val_lt,min_eq_right (Nat.mod_lt H hq).le]
  exact Nat.mod_lt H hq

/-- Recover the prescribed total from its selected parity bits. -/
theorem total_target {q : ℕ} (N : ℕ) (parity : Fin q → ℕ) (hq : 0<q)
    (hsmall : (∑ i, parity i)≤N) (hpar : N%2=(∑ i, parity i)%2) :
    ∑ i, size ((N-∑ i, parity i)/2) parity i = N := by
  rw [total_exact _ parity hq]
  omega

theorem baseline_width_formula (N F q : ℕ) :
    (N-F)/2/q = (N-F)/(2*q) := by rw [Nat.div_div_eq_div_mul]

/-- Positive common band width guarantees pieces have at least two vertices. -/
theorem size_ge_two {q : ℕ} (H : ℕ) (parity : Fin q → ℕ)
    (hW : 1≤H/q) (i : Fin q) : 2≤size H parity i := by
  simp only [size,upper,lower]
  omega

/-- Select one parity-bearing piece in each group, from coverage alone. -/
theorem exists_group_parity {m q : ℕ} (name : Fin q → Fin m)
    (covers : Function.Surjective name) (f : Fin m → ℕ) (hf : ∀ g, f g≤1) :
    ∃ p : Fin q → ℕ, (∀ i, p i≤1) ∧
      (∀ g, (∑ i, if name i=g then p i else 0)=f g) := by
  classical
  choose rep hrep using covers
  have hi : Function.Injective rep := by
    intro a b h
    have := congrArg name h
    simpa only [hrep] using this
  let p : Fin q → ℕ := fun i => ∑ g, if rep g=i then f g else 0
  have hp_rep (g : Fin m) : p (rep g)=f g := by
    dsimp [p]
    simp only [hi.eq_iff]
    simp
  have hp_zero (i : Fin q) (h : ¬∃ g, rep g=i) : p i=0 := by
    dsimp [p]
    apply Finset.sum_eq_zero
    intro g hg
    simp only [if_neg (fun hgi => h ⟨g,hgi⟩)]
  refine ⟨p,?_,?_⟩
  · intro i
    by_cases h : ∃ g, rep g=i
    · obtain ⟨g,rfl⟩ := h
      rw [hp_rep]
      exact hf g
    · rw [hp_zero i h]; omega
  · intro g
    have he (i : Fin q) : (if name i=g then p i else 0) =
        if i=rep g then f g else 0 := by
      by_cases h : i=rep g
      · subst i; simp [hrep,hp_rep]
      · rw [if_neg h]
        by_cases hn : name i=g
        · rw [if_pos hn]
          dsimp [p]
          apply Finset.sum_eq_zero
          intro a ha
          have hra : rep a ≠ i := by
            intro hr
            have hag : a=g := by rw [← hrep a,hr,hn]
            exact h (hr.symm.trans (congrArg rep hag))
          simp [hra]
        · simp [hn]
    simp_rw [he]
    simp

end ExactPath.PieceBaseline
