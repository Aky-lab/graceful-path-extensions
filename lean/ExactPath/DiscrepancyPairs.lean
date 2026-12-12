import ExactPath.Discrepancy

namespace ExactPath.Discrepancy

@[simp] theorem mem_flattenPairs {α : Type*} {x : α} {ps : List (α × α)} :
    x ∈ flattenPairs ps ↔ ∃ p ∈ ps, x = p.1 ∨ x = p.2 := by
  simp [flattenPairs, List.mem_flatMap]

/-- Extremal pairs retain both original entries. -/
theorem pair_entries_mem {α : Type*} {ps : List (α × α)} {p : α × α}
    (hp : p ∈ ps) : p.1 ∈ flattenPairs ps ∧ p.2 ∈ flattenPairs ps := by
  constructor
  · exact mem_flattenPairs.mpr ⟨p,hp,Or.inl rfl⟩
  · exact mem_flattenPairs.mpr ⟨p,hp,Or.inr rfl⟩

/-- The scalar fact behind inward pairing: an inner pair changes the sum
of the outer extremes by at most the original interval width. -/
theorem extreme_pair_difference {a b x y lo hi : ℝ}
    (ha : lo ≤ a) (hb : b ≤ hi)
    (hax : a ≤ x) (hay : a ≤ y) (hxb : x ≤ b) (hyb : y ≤ b) :
    |(a+b)-(x+y)| ≤ hi-lo := by
  rw [abs_le]
  constructor <;> linarith

/-- Remove the two extremes repeatedly. The leftover is empty or the
single middle entry. Pair sums have diameter at most the original width. -/
theorem exists_extreme_pairing_sorted {α : Type*} (w : α → ℝ)
    (l : List α) (lo hi : ℝ)
    (hsort : l.Pairwise (fun a b => w a ≤ w b))
    (hlo : ∀ a ∈ l, lo ≤ w a) (hhi : ∀ a ∈ l, w a ≤ hi) :
    ∃ ps : List (α × α), ∃ r : List α,
      (flattenPairs ps ++ r).Perm l ∧ r.length ≤ 1 ∧
      (∀ p ∈ ps, ∀ q ∈ ps, |pairSum w p - pairSum w q| ≤ hi-lo) := by
  classical
  cases l with
  | nil => exact ⟨[], [], by simp, by simp, by simp⟩
  | cons a tail =>
    by_cases ht : tail = []
    · subst tail
      exact ⟨[], [a], by simp, by simp, by simp⟩
    · let b := tail.getLast ht
      let mid := tail.dropLast
      have heq : mid ++ [b] = tail := List.dropLast_append_getLast ht
      have hsorted := List.pairwise_cons.mp hsort
      have hmidSort : mid.Pairwise (fun a b => w a ≤ w b) := by
        rw [← heq, List.pairwise_append] at hsorted
        exact hsorted.2.1
      have hmidMem : ∀ x ∈ mid, x ∈ tail := by
        intro x hx
        rw [← heq]
        exact List.mem_append_left _ hx
      have hmidlo : ∀ x ∈ mid, lo ≤ w x :=
        fun x hx => hlo x (List.mem_cons_of_mem a (hmidMem x hx))
      have hmidhi : ∀ x ∈ mid, w x ≤ hi :=
        fun x hx => hhi x (List.mem_cons_of_mem a (hmidMem x hx))
      obtain ⟨ps, r, hp, hr, hspread⟩ :=
        exists_extreme_pairing_sorted w mid lo hi hmidSort hmidlo hmidhi
      have hperm : (flattenPairs ((a,b) :: ps) ++ r).Perm (a :: tail) := by
        change (a :: b :: (flattenPairs ps ++ r)).Perm (a :: tail)
        apply List.Perm.cons
        have hm : (b :: (flattenPairs ps ++ r)).Perm ((flattenPairs ps ++ r) ++ [b]) :=
          by simpa using (List.perm_append_comm (l₁ := [b]) (l₂ := flattenPairs ps ++ r))
        exact hm.trans ((hp.append_right [b]).trans (by rw [heq]))
      refine ⟨(a,b) :: ps, r, hperm, hr, ?_⟩
      have hbmem : b ∈ tail := List.getLast_mem ht
      have hbound : ∀ p ∈ ps, |pairSum w (a,b) - pairSum w p| ≤ hi-lo := by
        intro p hpm
        have hmem := pair_entries_mem hpm
        have hx : p.1 ∈ mid := hp.mem_iff.mp (List.mem_append_left _ hmem.1)
        have hy : p.2 ∈ mid := hp.mem_iff.mp (List.mem_append_left _ hmem.2)
        have hlast : ∀ x ∈ mid, w x ≤ w b := by
          have hh := hsorted.2
          rw [← heq, List.pairwise_append] at hh
          exact fun x hx => hh.2.2 x hx b (by simp)
        exact extreme_pair_difference
          (hlo a List.mem_cons_self) (hhi b (List.mem_cons_of_mem a hbmem))
          (hsorted.1 _ (hmidMem _ hx)) (hsorted.1 _ (hmidMem _ hy))
          (hlast _ hx) (hlast _ hy)
      intro p hp' q hq'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · have hwidth : 0 ≤ hi-lo := by
            have := hlo a List.mem_cons_self
            have := hhi a List.mem_cons_self
            linarith
          simpa using hwidth
        · exact hbound q hq'
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · simpa [abs_sub_comm] using hbound p hp'
        · exact hspread p hp' q hq'
termination_by l.length
decreasing_by
  simp_wf
  subst l
  simp only [List.length_cons]
  omega

/-- An arbitrary finite list admits the inward-extreme pairing. Sorting is
performed inside the proof; no sorted order or balanced permutation is assumed. -/
theorem exists_extreme_pairing {α : Type*} (w : α → ℝ)
    (l : List α) (lo hi : ℝ)
    (hlo : ∀ a ∈ l, lo ≤ w a) (hhi : ∀ a ∈ l, w a ≤ hi) :
    ∃ ps : List (α × α), ∃ r : List α,
      (flattenPairs ps ++ r).Perm l ∧ r.length ≤ 1 ∧
      (∀ p ∈ ps, ∀ q ∈ ps, |pairSum w p - pairSum w q| ≤ hi-lo) := by
  classical
  let sorted := l.mergeSort (fun a b => decide (w a ≤ w b))
  have hp : sorted.Perm l := List.mergeSort_perm _ _
  have hs : sorted.Pairwise (fun a b => w a ≤ w b) := by
    have hh := List.pairwise_mergeSort
      (le := fun a b => decide (w a ≤ w b))
      (by intro a b c hab hbc; simpa using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) l
    simpa [sorted] using hh
  obtain ⟨ps,r,hpr,hr,hspread⟩ := exists_extreme_pairing_sorted w sorted lo hi hs
    (fun a ha => hlo a (hp.mem_iff.mp ha)) (fun a ha => hhi a (hp.mem_iff.mp ha))
  exact ⟨ps,r,hpr.trans hp,hr,hspread⟩

end ExactPath.Discrepancy
