import ExactPath.DiscrepancyMean

namespace ExactPath.Discrepancy

@[simp] theorem pairSum_centered {α : Type*} (w : α → ℝ) (μ : ℝ) (p : α × α) :
    pairSum (fun a => w a-μ) p = pairSum w p - 2*μ := by
  simp only [pairSum]
  ring

theorem flattenPairs_perm {α : Type*} {ps qs : List (α × α)} (h : ps.Perm qs) :
    (flattenPairs ps).Perm (flattenPairs qs) := by
  exact h.flatMap_right (fun p => [p.1,p.2])

theorem sum_flattenPairs {α : Type*} (f : α → ℝ) (ps : List (α × α)) :
    ((flattenPairs ps).map f).sum = (ps.map (pairSum f)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [pairSum, ih, add_assoc]

/-- A genuine inward pairing followed by a greedy permutation of its pairs.
The mean, pair order, and possible singleton are all produced by the theorem. -/
theorem exists_width_balanced_pairs {α : Type*} (w : α → ℝ)
    (l : List α) (lo hi : ℝ) (hinterval : lo ≤ hi)
    (hlo : ∀ a ∈ l, lo ≤ w a) (hhi : ∀ a ∈ l, w a ≤ hi) :
    ∃ μ : ℝ, ∃ ps : List (α × α), ∃ r : List α,
      lo ≤ μ ∧ μ ≤ hi ∧ (flattenPairs ps ++ r).Perm l ∧ r.length ≤ 1 ∧
      (∀ j, |prefixSum (pairSum (fun a => w a-μ)) ps j| ≤ hi-lo) ∧
      (ps.map (pairSum (fun a => w a-μ))).sum = 0 := by
  classical
  obtain ⟨ps,r,hp,hr,hspread⟩ := exists_extreme_pairing w l lo hi hlo hhi
  have hD : 0 ≤ hi-lo := by linarith
  by_cases hn : ps = []
  · subst ps
    exact ⟨lo,[],r,le_rfl,hinterval,hp,hr,by simpa [prefixSum] using fun _ : ℕ => hD,by simp⟩
  · let μ := mean (ps.map (pairSum w)) / 2
    have hne : ps.map (pairSum w) ≠ [] := by simpa using hn
    have hbounds : 2*lo ≤ mean (ps.map (pairSum w)) ∧
        mean (ps.map (pairSum w)) ≤ 2*hi := by
      apply mean_bounds _ hne
      · intro x hx
        obtain ⟨p,hpm,rfl⟩ := List.mem_map.mp hx
        have hem := pair_entries_mem hpm
        have h₁ := hlo p.1 (hp.mem_iff.mp (List.mem_append_left _ hem.1))
        have h₂ := hlo p.2 (hp.mem_iff.mp (List.mem_append_left _ hem.2))
        dsimp [pairSum]
        linarith
      · intro x hx
        obtain ⟨p,hpm,rfl⟩ := List.mem_map.mp hx
        have hem := pair_entries_mem hpm
        have h₁ := hhi p.1 (hp.mem_iff.mp (List.mem_append_left _ hem.1))
        have h₂ := hhi p.2 (hp.mem_iff.mp (List.mem_append_left _ hem.2))
        dsimp [pairSum]
        linarith
    have hμ : lo ≤ μ ∧ μ ≤ hi := by dsimp [μ]; constructor <;> linarith [hbounds.1,hbounds.2]
    obtain ⟨qs,hq,hprefix⟩ := exists_mean_balanced_perm (pairSum w) ps (hi-lo) hD hn hspread
    have hfun : pairSum (fun a => w a-μ) =
        (fun p => pairSum w p-mean (ps.map (pairSum w))) := by
      funext p
      simp only [pairSum_centered, μ]
      ring
    refine ⟨μ,qs,r,hμ.1,hμ.2,(flattenPairs_perm hq |>.append_right r).trans hp,hr,?_,?_⟩
    · simpa only [hfun] using hprefix
    · rw [(hq.map (pairSum (fun a => w a-μ))).sum_eq, hfun]
      exact centered_sum_zero (pairSum w) ps hn

/-- An interval contains its mean, so every individual deviation is bounded
by its width. -/
theorem abs_sub_le_width {x μ lo hi : ℝ} (hxlo : lo ≤ x) (hxhi : x ≤ hi)
    (hμlo : lo ≤ μ) (hμhi : μ ≤ hi) : |x-μ| ≤ hi-lo := by
  rw [abs_le]
  constructor <;> linarith

/-- A list of length at most one contributes at most one individual bound. -/
theorem short_sum_bound {α : Type*} (f : α → ℝ) (r : List α) (D : ℝ)
    (hD : 0 ≤ D) (hr : r.length ≤ 1) (hf : ∀ a ∈ r, |f a| ≤ D) :
    |(r.map f).sum| ≤ D := by
  cases r with
  | nil => simpa using hD
  | cons a r =>
    have he : r = [] := by simpa using hr
    subst r
    simpa using hf a List.mem_cons_self

/-- Append a short suffix without paying its error before the suffix starts.
This retains sharp constants rather than adding the suffix error everywhere. -/
theorem prefix_bound_append {α : Type*} (f : α → ℝ) (l r : List α)
    (s C : ℝ) (hl : ∀ j, |s+prefixSum f l j| ≤ C)
    (hr : ∀ j, |s+(l.map f).sum+prefixSum f r j| ≤ C) :
    ∀ j, |s+prefixSum f (l++r) j| ≤ C := by
  intro j
  by_cases hj : j ≤ l.length
  · simpa [prefixSum, List.take_append, Nat.sub_eq_zero_of_le hj] using hl j
  · have hj' : l.length ≤ j := by omega
    simpa [prefixSum, List.take_append, List.take_of_length_le hj', List.map_append,
      List.sum_append, add_assoc] using hr (j-l.length)

/-- The manuscript's 3D prefix and 2D final bounds, with a distinguished
first piece and a singleton only after all balanced pairs. -/
theorem distinguished_width_bounds {α : Type*} (w : α → ℝ) (a : α)
    (ps : List (α × α)) (r : List α) (μ D : ℝ) (hD : 0 ≤ D)
    (ha : |w a-μ| ≤ D)
    (hw : ∀ x ∈ flattenPairs ps ++ r, |w x-μ| ≤ D)
    (hr : r.length ≤ 1)
    (hp : ∀ j, |prefixSum (pairSum (fun x => w x-μ)) ps j| ≤ D)
    (ht : (ps.map (pairSum (fun x => w x-μ))).sum = 0) :
    (∀ j, |prefixSum (fun x => w x-μ) (a :: (flattenPairs ps ++ r)) j| ≤ 3*D) ∧
    |((a :: (flattenPairs ps ++ r)).map (fun x => w x-μ)).sum| ≤ 2*D := by
  let f := fun x => w x-μ
  have hfirst : ∀ p ∈ ps, |f p.1| ≤ D := by
    intro p hpm
    exact hw p.1 (List.mem_append_left _ (pair_entries_mem hpm).1)
  have hpre : ∀ j, |f a + prefixSum f (flattenPairs ps) j| ≤ 2*D+D := by
    apply flattenPairs_prefix_bound f ps (f a) (2*D) D hD hfirst
    intro j
    exact (abs_add_le _ _).trans (by linarith [ha,hp j])
  have htot : ((flattenPairs ps).map f).sum = 0 := by rw [sum_flattenPairs]; exact ht
  have hshort : ∀ j, |prefixSum f r j| ≤ D := by
    intro j
    apply short_sum_bound f (r.take j) D hD
    · rw [List.length_take]
      exact (min_le_right _ _).trans hr
    · intro x hx
      exact hw x (List.mem_append_right _ (List.mem_of_mem_take hx))
  have happ := prefix_bound_append f (flattenPairs ps) r (f a) (3*D)
    (by intro j; simpa [show 2*D+D=3*D by ring] using hpre j)
    (by intro j; rw [htot,add_zero]; exact (abs_add_le _ _).trans (by linarith [ha,hshort j]))
  constructor
  · intro j
    cases j with
    | zero => simpa using (by linarith : 0 ≤ 3*D)
    | succ j => simpa using happ j
  · change |((a :: (flattenPairs ps ++ r)).map f).sum| ≤ 2*D
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, htot, zero_add]
    have hs := short_sum_bound f r D hD hr (fun x hx => hw x (List.mem_append_right _ hx))
    exact (abs_add_le _ _).trans (by linarith [ha,hs])

end ExactPath.Discrepancy
