import ExactPath.DiscrepancyWidths

namespace ExactPath.Discrepancy

@[simp] theorem prefixSum_map {α β : Type*} (f : β → ℝ) (g : α → β)
    (l : List α) (j : ℕ) : prefixSum f (l.map g) j = prefixSum (fun a => f (g a)) l j := by
  simp [prefixSum, List.map_map, Function.comp_def]

@[simp] theorem prefixSum_length {α : Type*} (f : α → ℝ) (l : List α) :
    prefixSum f l l.length = (l.map f).sum := by simp [prefixSum]

/-- Pair flips preserve both their width sums and the multiset of their entries. -/
theorem orientations_preserve {α : Type*} (w : α → ℝ) {ps qs : List (α × α)}
    (h : List.Forall₂ (fun p q => q = p ∨ q = (p.2,p.1)) ps qs) :
    qs.map (pairSum w) = ps.map (pairSum w) ∧ (flattenPairs qs).Perm (flattenPairs ps) := by
  induction h with
  | nil => exact ⟨rfl,List.Perm.refl _⟩
  | @cons p q ps qs hp h ih =>
    obtain ⟨he,hperm⟩ := ih
    rcases hp with hp | hp
    · subst q
      exact ⟨by simp [he], by simpa using (hperm.cons p.2).cons p.1⟩
    · subst q
      constructor
      · simp [pairSum,he,add_comm]
      · change (p.2 :: p.1 :: flattenPairs qs).Perm (p.1 :: p.2 :: flattenPairs ps)
        exact (List.Perm.swap _ _ _).trans ((hperm.cons p.2).cons p.1)

/-- Equality of mapped weights gives equality of all weighted prefix sums. -/
theorem prefixSum_eq_of_map_eq {α β : Type*} (f : α → ℝ) (g : β → ℝ)
    {l : List α} {r : List β} (h : l.map f = r.map g) (j : ℕ) :
    prefixSum f l j = prefixSum g r j := by
  simpa only [prefixSum, List.map_take] using congrArg (fun q : List ℝ => (q.take j).sum) h

/-- The alternating signed deviations of a pair beginning at odd depth. -/
def errorPairs {α : Type*} (g : α → ℝ) (ps : List (α × α)) : List (ℝ × ℝ) :=
  ps.map (fun p => (-g p.1,g p.2))

@[simp] theorem errorPairs_prefix {α : Type*} (g : α → ℝ) (ps : List (α × α)) (j : ℕ) :
    prefixSum (pairSum id) (errorPairs g ps) j =
      prefixSum (fun p => g p.2-g p.1) ps j := by
  simp [errorPairs,pairSum,sub_eq_add_neg,add_comm]

/-- The left-block errors in the distinguished-first, paired, singleton-last
order. Nondistinguished depths alternate negative and positive signs. -/
def leftErrors {α : Type*} (e₀ : ℝ) (g : α → ℝ) (ps : List (α × α)) (r : List α) : List ℝ :=
  e₀ :: (flattenPairs (errorPairs g ps) ++ r.map (fun a => -g a))

/-- All left-block boundaries incur at most 3c class error. -/
theorem leftErrors_prefix_bound {α : Type*} (e₀ c : ℝ) (g : α → ℝ)
    (ps : List (α × α)) (r : List α) (hc : 0 ≤ c) (he : |e₀| ≤ c)
    (hg : ∀ a ∈ flattenPairs ps ++ r, |g a| ≤ c/2)
    (hr : r.length ≤ 1)
    (hp : ∀ j, |prefixSum (fun p => g p.2-g p.1) ps j| ≤ c) :
    ∀ j, |prefixSum id (leftErrors e₀ g ps r) j| ≤ 3*c := by
  have hfirst : ∀ p ∈ errorPairs g ps, |id p.1| ≤ c/2 := by
    intro p hpm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hpm
    simpa using hg q.1 (List.mem_append_left _ (pair_entries_mem hq).1)
  have hcomplete : ∀ j, |e₀+prefixSum (pairSum id) (errorPairs g ps) j| ≤ 2*c := by
    intro j
    rw [errorPairs_prefix]
    exact (abs_add_le _ _).trans (by linarith [hp j,he])
  have hpre := flattenPairs_prefix_bound id (errorPairs g ps) e₀ (2*c) (c/2)
    (by linarith) hfirst hcomplete
  have htotal : |e₀+(List.map id (flattenPairs (errorPairs g ps))).sum| ≤ 2*c := by
    rw [sum_flattenPairs]
    simpa using hcomplete (errorPairs g ps).length
  have hshort : ∀ j, |prefixSum id (r.map (fun a => -g a)) j| ≤ c/2 := by
    intro j
    rw [prefixSum_map]
    apply short_sum_bound (fun a => -g a) (r.take j) (c/2) (by linarith)
    · rw [List.length_take]; exact (min_le_right _ _).trans hr
    · intro a ha
      simpa using hg a (List.mem_append_right _ (List.mem_of_mem_take ha))
  have happ := prefix_bound_append id (flattenPairs (errorPairs g ps))
    (r.map (fun a => -g a)) e₀ (3*c)
    (by intro j; exact (hpre j).trans (by linarith))
    (by intro j; exact (abs_add_le _ _).trans (by linarith [htotal,hshort j]))
  intro j
  cases j with
  | zero => simpa using (by linarith : 0 ≤ 3*c)
  | succ j => simpa [leftErrors] using happ j

/-- Width-balanced pairs can be oriented without changing any completed-pair
width discrepancy, while independently bounding the class discrepancy. -/
theorem orient_width_balanced_pairs {α : Type*} (w g : α → ℝ)
    (ps : List (α × α)) (μ D c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ a ∈ flattenPairs ps, |g a| ≤ c/2)
    (hw : ∀ j, |prefixSum (pairSum (fun a => w a-μ)) ps j| ≤ D)
    (ht : (ps.map (pairSum (fun a => w a-μ))).sum = 0) :
    ∃ qs : List (α × α),
      (flattenPairs qs).Perm (flattenPairs ps) ∧
      (∀ j, |prefixSum (pairSum (fun a => w a-μ)) qs j| ≤ D) ∧
      (qs.map (pairSum (fun a => w a-μ))).sum = 0 ∧
      (∀ j, |prefixSum (fun p => g p.2-g p.1) qs j| ≤ c) := by
  have hpair : ∀ p ∈ ps, |g p.2-g p.1| ≤ c := by
    intro p hp
    have hh := pair_entries_mem hp
    exact (abs_sub _ _).trans (by linarith [hg p.1 hh.1,hg p.2 hh.2])
  obtain ⟨qs,hq,hb⟩ := exists_oriented_pairs g ps 0 c (by simpa using hc) hpair
  obtain ⟨hmap,hperm⟩ := orientations_preserve (fun a => w a-μ) hq
  refine ⟨qs,hperm,?_,?_,?_⟩
  · intro j
    rw [prefixSum_eq_of_map_eq _ _ hmap]
    exact hw j
  · simpa [hmap] using ht
  · simpa using hb

end ExactPath.Discrepancy
