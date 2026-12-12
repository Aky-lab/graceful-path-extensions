import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

namespace ExactPath.StarPairArmOrder

/-- The distinguished leaf comes first, then odd, positive even, and zero arms. -/
noncomputable def armClass {L : Type*} (count : L → ℕ) (a x : L) : ℕ :=
  by
    classical
    exact if x = a then 0 else if Odd (count x) then 1 else if 0 < count x then 2 else 3

 theorem exists_sorted {L : Type*} [Fintype L] (count : L → ℕ) (a : L) :
    ∃ e : L ≃ Fin (Fintype.card L), (e a).val = 0 ∧
      Monotone (fun i => armClass count a (e.symm i)) := by
  classical
  let n := Fintype.card L
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨a⟩
  let r := Fintype.equivFin L
  let key := fun x => armClass count a x * n + (r x).val
  have hkey : Function.Injective key := by
    intro x y h
    have hx := (r x).isLt
    have hy := (r y).isLt
    have hm := congrArg (fun k => k % n) h
    simp [key, n, Nat.add_mod, Nat.mod_eq_of_lt hx,
      Nat.mod_eq_of_lt hy] at hm
    exact r.injective (Fin.ext hm)
  letI : LinearOrder L := LinearOrder.lift' key hkey
  let f := Fintype.orderIsoFinOfCardEq L rfl
  refine ⟨f.symm.toEquiv, ?_, ?_⟩
  · have ha : ∀ x, a ≤ x := by
      intro x
      change key a ≤ key x
      by_cases hx : x = a
      · subst x; exact le_rfl
      · have hc : 1 ≤ armClass count a x := by
          simp only [armClass, if_neg hx]
          split_ifs <;> omega
        have hr := (r a).isLt
        dsimp [key]
        have haa : armClass count a a = 0 := by simp [armClass]
        rw [haa]
        dsimp [n] at *
        nlinarith
    have h := f.symm.monotone (ha (f ⟨0, hn⟩))
    have hh : (f.symm a).val ≤ 0 := by
      have h' : f.symm a ≤ ⟨0, hn⟩ := by simpa only [OrderIso.symm_apply_apply] using h
      exact h'
    exact Nat.eq_zero_of_le_zero hh
  · intro i j hij
    have h := f.monotone hij
    change key (f i) ≤ key (f j) at h
    change armClass count a (f i) ≤ armClass count a (f j)
    have hi := (r (f i)).isLt
    have hj := (r (f j)).isLt
    dsimp [key] at h
    dsimp [n] at *
    nlinarith

/-- Every nonempty sublevel set of a monotone finite sequence is a prefix. -/
theorem sublevel_prefix {n : ℕ} (hn : 0 < n) (g : Fin n → ℕ)
    (hg : Monotone g) (c : ℕ) (h0 : g ⟨0, hn⟩ ≤ c) :
    ∃ k : ℕ, k < n ∧ ∀ i : Fin n, g i ≤ c ↔ i.val ≤ k := by
  classical
  let s := Finset.univ.filter (fun i => g i ≤ c)
  have hs : s.Nonempty := ⟨⟨0, hn⟩, by simp [s, h0]⟩
  let k := s.max' hs
  refine ⟨k.val, k.isLt, ?_⟩
  intro i
  constructor
  · intro hi
    exact s.le_max' i (by simp [s, hi])
  · intro hi
    have hk : g k ≤ c := (Finset.mem_filter.mp (s.max'_mem hs)).2
    exact (hg hi).trans hk

/-- Sorting a finite family of arm lengths, with a distinguished even arm first. -/
theorem exists_order {L : Type*} [Fintype L] (count : L → ℕ) (a : L)
    (ha : Even (count a)) :
    ∃ (e : L ≃ Fin (Fintype.card L)) (o p : ℕ),
      (e a).val = 0 ∧ o + p + 1 ≤ Fintype.card L ∧
      (∀ i, Odd (count (e.symm i)) ↔ 1 ≤ i.val ∧ i.val ≤ o) ∧
      (∀ i, 0 < count (e.symm i) ↔
        (i.val = 0 ∧ 0 < count a) ∨ (1 ≤ i.val ∧ i.val ≤ o + p)) := by
  classical
  obtain ⟨e, he, hm⟩ := exists_sorted count a
  have hn : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
  have hea : e a = ⟨0, hn⟩ := Fin.ext he
  have hzero : e.symm ⟨0, hn⟩ = a := by rw [← hea]; simp
  let g := fun i => armClass count a (e.symm i)
  have hg0 : g ⟨0, hn⟩ = 0 := by simp [g, hzero, armClass]
  obtain ⟨o, ho, hodd⟩ := sublevel_prefix hn g hm 1 (by omega)
  obtain ⟨q, hq, hpos⟩ := sublevel_prefix hn g hm 2 (by omega)
  have hoq : o ≤ q := by
    apply (hpos ⟨o, ho⟩).mp
    have := (hodd ⟨o, ho⟩).mpr (le_refl o)
    omega
  have hidx : ∀ i : Fin (Fintype.card L), e.symm i = a ↔ i.val = 0 := by
    intro i
    constructor
    · intro hi
      have := congrArg e hi
      simpa [he] using congrArg Fin.val this
    · intro hi
      have : i = ⟨0, hn⟩ := Fin.ext hi
      simpa [this] using hzero
  refine ⟨e, o, q - o, he, by omega, ?_, ?_⟩
  · intro i
    have hc := hodd i
    have hi := hidx i
    have hna : ¬Odd (count a) := Nat.not_odd_iff_even.mpr ha
    dsimp [g, armClass] at hc
    by_cases hx : e.symm i = a
    · simp only [hx, hna, false_iff]
      have := hi.mp hx
      omega
    · simp only [if_neg hx] at hc
      have hnz : i.val ≠ 0 := fun hz => hx (hi.mpr hz)
      by_cases hod : Odd (count (e.symm i))
      · simp only [if_pos hod] at hc
        have hle := hc.mp (by omega)
        simp only [hod, true_iff]
        exact ⟨by omega, hle⟩
      · simp only [if_neg hod] at hc
        have hnle : ¬i.val ≤ o := by
          intro hh
          have hh' := hc.mpr hh
          split_ifs at hh' <;> omega
        simp only [hod, false_iff]
        omega
  · intro i
    have hc := hpos i
    have hi := hidx i
    dsimp [g, armClass] at hc
    by_cases hx : e.symm i = a
    · have hz := hi.mp hx
      simp [hx, hz]
    · have hnz : i.val ≠ 0 := fun hz => hx (hi.mpr hz)
      simp only [if_neg hx] at hc
      by_cases hod : Odd (count (e.symm i))
      · have hp : 0 < count (e.symm i) := by
          have := Nat.odd_iff.mp hod
          omega
        simp only [if_pos hod] at hc
        have hle : i.val ≤ q := hc.mp (by omega)
        simp only [hp, true_iff]
        exact Or.inr ⟨by omega, by omega⟩
      · simp only [if_neg hod] at hc
        split_ifs at hc <;> simp_all <;> omega

end ExactPath.StarPairArmOrder
