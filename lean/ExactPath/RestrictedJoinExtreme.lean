import ExactPath.RestrictedJoinRanks

namespace ExactPath
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

namespace AlphaLabeling

theorem cut_zero_order_zero (f : AlphaLabeling G n) (hc : f.cut = 0) : n = 0 := by
  by_contra hn
  obtain ⟨a,b,_,ha,_,_⟩ := f.exists_oriented_length (d := 1) le_rfl (by omega)
  omega

theorem cut_top_order_zero (f : AlphaLabeling G n) (hc : f.cut = n+1) : n = 0 := by
  by_contra hn
  obtain ⟨a,b,_,_,hb,_⟩ := f.exists_oriented_length (d := 1) le_rfl (by omega)
  have := (f.label b).isLt
  omega

theorem no_extreme (f : AlphaLabeling G n) (c : V) {j : ℕ}
    (hm : MatchingAwayFrom G c) (A : Arms G c j) (hj : 2 ≤ j) :
    (f.label c).val ≠ 0 ∧ (f.label c).val ≠ n := by
  constructor
  · exact f.not_center_zero c hm A hj
  · intro hc
    apply f.complement.not_center_zero c hm A hj
    change (Fin.revPerm (f.label c)).val = 0
    simp [hc]

end AlphaLabeling

namespace GracefulLabeling

theorem adj_extremes (f : GracefulLabeling G n) {a b : V}
    (ha : (f.label a).val = 0) (hb : (f.label b).val = n) (hn : 0 < n) : G.Adj a b := by
  have ea : a = f.atRank 0 (by omega) := f.label_injective (by simpa using ha)
  have eb : b = f.atRank n le_rfl := f.label_injective (by simpa using hb)
  simpa [ea,eb] using f.largest_adj hn

theorem singleton (f : GracefulLabeling G n) (hn : n = 0) (a b : V) : a = b := by
  apply f.label_injective
  have := (f.label a).isLt
  have := (f.label b).isLt
  dsimp
  omega

end GracefulLabeling

/-- In an all-crossing insertion, an inner extreme can remain an extreme only
when the outer tree is one direct center leaf. -/
theorem restricted_inner_extreme (f : GracefulLabeling G n) (g : AlphaLabeling H m)
    (r : V) (w : W) (F : GracefulLabeling (bridgeGraph G H r w) (n+m+1))
    (order : F.label = intervalLabel f g.toGracefulLabeling g.cut g.cut_le)
    (c : V) (hc : (F.label (.inl c)).val = 0 ∨ (F.label (.inl c)).val = n+m+1) :
    m = 0 ∧ r = c ∧ ((f.label c).val = 0 ∨ (f.label c).val = n) := by
  have hfc : (F.label (.inl c)).val = g.cut + (f.label c).val := by rw [order]; rfl
  have hfw : (F.label (.inr w)).val =
      if (g.label w).val < g.cut then (g.label w).val else (g.label w).val+(n+1) := by
    rw [order]; rfl
  have hc' := (f.label c).isLt
  have hw' := (g.label w).isLt
  have hcut := g.cut_le
  rcases hc with hc | hc
  · have cut : g.cut = 0 := by omega
    have mz := g.cut_zero_order_zero cut
    have fw : (F.label (.inr w)).val = n+m+1 := by rw [cut] at hfw; simp only [not_lt_zero,if_false] at hfw; omega
    have adj := F.adj_extremes hc fw (by omega)
    have hrc : c = r ∧ w = w := by simpa using adj
    exact ⟨mz,hrc.1.symm,Or.inl (by omega)⟩
  · have cut : g.cut = m+1 := by omega
    have mz := g.cut_top_order_zero cut
    have fw : (F.label (.inr w)).val = 0 := by
      rw [if_pos (by omega)] at hfw
      omega
    have adj := (F.adj_extremes fw hc (by omega)).symm
    have hrc : c = r ∧ w = w := by simpa using adj
    exact ⟨mz,hrc.1.symm,Or.inr (by omega)⟩

/-- Any number of extra ordinary center leaves is allowed: three long arms and
an extreme center already obstruct the actual all-crossing recursion. -/
theorem RestrictedJoin.no_extreme {f : GracefulLabeling G n} (h : RestrictedJoin G f) :
    ∀ c, MatchingAwayFrom G c → AlphaLabeling.Arms G c 3 →
      (f.label c).val ≠ 0 ∧ (f.label c).val ≠ n := by
  induction h with
  | alpha f tree =>
    intro c hm A
    exact f.no_extreme c hm A (by omega)
  | @join V W n m G H f g r w tree F order inner ih =>
    intro c hm A
    cases c with
    | inl c =>
      have nope : ¬((F.label (.inl c)).val = 0 ∨ (F.label (.inl c)).val = n+m+1) := by
        intro hc
        obtain ⟨mz,rc,hc'⟩ := restricted_inner_extreme f g r w F order c hc
        subst r
        obtain ⟨A'⟩ := A.retain_all_inl (fun x => g.toGracefulLabeling.singleton mz x w)
        have hh := ih c (matching_bridge_inl hm) A'
        exact hc'.elim hh.1 hh.2
      exact ⟨fun hh => nope (Or.inl hh), fun hh => nope (Or.inr hh)⟩
    | inr c =>
      obtain ⟨A'⟩ := A.retain_inr hm
      have no := g.no_extreme c (matching_bridge_inr hm) A' (by omega)
      have hv : (F.label (.inr c)).val =
          if (g.label c).val < g.cut then (g.label c).val else (g.label c).val+(n+1) := by
        rw [order]; rfl
      have hb := (g.label c).isLt
      constructor <;> intro hc <;> split at hv <;> omega
  | transport e f built ih =>
    intro c hm A
    exact ih (e c) (hm.mapIso e) (A.mapIso e)
  | reflect f built ih =>
    intro c hm A
    have hh := ih c hm A
    have hb := (f.label c).isLt
    simp only [GracefulLabeling.complement, Equiv.trans_apply, rev_value]
    omega

end ExactPath
