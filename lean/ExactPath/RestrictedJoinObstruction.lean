import ExactPath.RestrictedJoinReflection

namespace ExactPath
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- A final join cannot put the center of four long arms at rank one. -/
theorem restricted_join_not_one (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (r : V) (w : W) (F : GracefulLabeling (bridgeGraph G H r w) (n+m+1))
    (order : F.label = intervalLabel f g.toGracefulLabeling g.cut g.cut_le)
    (inner : RestrictedJoin G f) (c : V ⊕ W)
    (hm : MatchingAwayFrom (bridgeGraph G H r w) c)
    (A : AlphaLabeling.Arms (bridgeGraph G H r w) c 4)
    (hc : (F.label c).val = 1) : False := by
  cases c with
  | inr c =>
    obtain ⟨A'⟩ := A.retain_inr hm
    have hmc := matching_bridge_inr hm
    have hv : (F.label (.inr c)).val =
        if (g.label c).val < g.cut then (g.label c).val else (g.label c).val+(n+1) := by
      rw [order]; rfl
    have small : (g.label c).val = 0 ∨ (g.label c).val = 1 := by split at hv <;> omega
    rcases small with h0 | h1
    · exact g.not_center_zero c hmc A' (by omega) h0
    · exact g.not_center_one c hmc A' (by omega) h1
  | inl c =>
    have hv : (F.label (.inl c)).val = g.cut+(f.label c).val := by rw [order]; rfl
    by_cases cut : g.cut = 0
    · have mz := g.cut_zero_order_zero cut
      have fw : (F.label (.inr w)).val = n+m+1 := by
        rw [order,intervalLabel_inr]
        have hw := (g.label w).isLt
        rw [if_neg (by omega)]
        omega
      have hb := A.order_bound F
      have forced := F.center_one_forced_arm (.inl c) hm (by omega) hc
      have ht : F.atRank (n+m+1) le_rfl = .inr w := F.label_injective (by simpa using fw.symm)
      rw [ht] at forced
      have cr : c = r := (bridgeGraph_adj_cross G H r w c w).mp forced.1 |>.1
      let z := f.atRank 0 (by omega)
      have hz : (F.label (.inl z)).val = 0 := by rw [order,intervalLabel_inl]; simp [cut,z]
      have edge := F.adj_extremes hz fw (by omega)
      have zr : z = r := (bridgeGraph_adj_cross G H r w z w).mp edge |>.1
      have eq : z = c := zr.trans cr.symm
      rw [eq] at hz
      omega
    · have cut1 : g.cut = 1 := by omega
      have fc : (f.label c).val = 0 := by omega
      obtain ⟨A'⟩ := A.retain_inl hm
      exact (inner.no_extreme c (matching_bridge_inl hm) A').1 fc

/-- A graph whose noncenter edges form a matching and which has four long arms
cannot be constructed by the all-crossing recursion, even with arbitrary alpha bases. -/
theorem RestrictedJoin.no_four_arms {f : GracefulLabeling G n} (h : RestrictedJoin G f) :
    ∀ c, MatchingAwayFrom G c → AlphaLabeling.Arms G c 4 → False := by
  induction h with
  | @alpha V n G f tree =>
    intro c hm A
    have ne := f.no_extreme c hm A (by omega)
    have one := f.not_center_one c hm A (by omega)
    have last := f.complement.not_center_one c hm A (by omega)
    have rank := f.toGracefulLabeling.matching_center_rank c hm
    have hb := (f.label c).isLt
    have hl : (f.label c).val+1 ≠ n := by
      intro hh
      apply last
      change (Fin.revPerm (f.label c)).val = 1
      rw [rev_value]
      omega
    rcases rank with hr | hr
    · exact one (by omega)
    · exact hl (by omega)
  | @join V W n m G H f g r w tree F order inner ih =>
    intro c hm A
    have build := RestrictedJoin.join f g r w tree F order inner
    have ne := build.no_extreme c hm (A.take (by omega : 3 ≤ 4))
    have one := restricted_join_not_one f g r w F order inner c hm A
    have revorder : F.complement.label = intervalLabel f.complement
        g.complement.toGracefulLabeling g.complement.cut g.complement.cut_le := by
      change F.label.trans Fin.revPerm = _
      rw [order,intervalLabel_complement]
    have last := restricted_join_not_one f.complement g.complement r w F.complement
      revorder (.reflect f inner) c hm A
    have rank := F.matching_center_rank c hm
    have hb := (F.label c).isLt
    have hl : (F.label c).val+1 ≠ n+m+1 := by
      intro hh
      apply last
      change (Fin.revPerm (F.label c)).val = 1
      rw [rev_value]
      omega
    rcases rank with hr | hr
    · exact one (by omega)
    · exact hl (by omega)
  | transport e f built ih =>
    intro c hm A
    exact ih (e c) (hm.mapIso e) (A.mapIso e)
  | reflect f built ih => exact ih

/-- Graph-level conclusion, quantified over all actual graceful vertex orders. -/
theorem not_restrictedConstructible_of_four_arms (c : V)
    (hm : MatchingAwayFrom G c) (A : AlphaLabeling.Arms G c 4) :
    ¬RestrictedConstructible G := by
  rintro ⟨n,f,hf⟩
  exact hf.no_four_arms c hm A

end ExactPath
