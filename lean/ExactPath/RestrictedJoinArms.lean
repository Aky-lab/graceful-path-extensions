import ExactPath.RestrictedJoinSemantics

namespace ExactPath
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
variable {r : V} {w : W}

/-- The two sides of a literal bridge can be exchanged without changing edges. -/
def restrictedBridgeSwap : bridgeGraph G H r w ≃g bridgeGraph H G w r where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [and_comm]

theorem matching_bridge_inl {c : V}
    (hm : MatchingAwayFrom (bridgeGraph G H r w) (.inl c)) :
    MatchingAwayFrom G c := by
  intro a b d ha hab had hb hd
  have h := hm (a := Sum.inl a) (b := Sum.inl b) (c := Sum.inl d)
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
  exact Sum.inl_injective h

theorem matching_bridge_inr {c : W}
    (hm : MatchingAwayFrom (bridgeGraph G H r w) (.inr c)) :
    MatchingAwayFrom H c := by
  intro a b d ha hab had hb hd
  have h := hm (a := Sum.inr a) (b := Sum.inr b) (c := Sum.inr d)
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
  exact Sum.inr_injective h

namespace AlphaLabeling.Arms

/-- A bridge can interrupt at most one arm based in one component. -/
theorem bad_inl_unique {c : V} {j : ℕ}
    (A : AlphaLabeling.Arms (bridgeGraph G H r w) (.inl c) j)
    (hm : MatchingAwayFrom (bridgeGraph G H r w) (.inl c)) :
    let good := fun i => ∃ a b, A.middle i = Sum.inl a ∧ A.tip i = Sum.inl b
    ∀ i l, ¬good i → ¬good l → i = l := by
  dsimp
  have bad : ∀ i, ¬(∃ a b, A.middle i = Sum.inl a ∧ A.tip i = Sum.inl b) →
      A.middle i = Sum.inr w ∨ (A.middle i = Sum.inl r ∧ A.tip i = Sum.inr w) := by
    intro i hi
    have hs := A.spoke i
    have ho := A.outer i
    cases hm' : A.middle i with
    | inl a =>
      cases ht : A.tip i with
      | inl b => exact False.elim (hi ⟨a,b,hm',ht⟩)
      | inr b =>
        simp only [hm',ht,bridgeGraph_adj_cross] at ho
        exact Or.inr ⟨congrArg Sum.inl ho.1,congrArg Sum.inr ho.2⟩
    | inr a =>
      simp only [hm',bridgeGraph_adj_cross] at hs
      exact Or.inl (congrArg Sum.inr hs.2)
  intro i l hi hl
  rcases bad i hi with hi | hi <;> rcases bad l hl with hl | hl
  · exact A.middle_injective hm (hi.trans hl.symm)
  · have hs := A.spoke i
    have hs' := A.spoke l
    simp only [hi,bridgeGraph_adj_cross] at hs
    rw [hl.1] at hs'
    have : G.Adj c r := by simpa using hs'
    exact False.elim (this.ne hs.1)
  · have hs := A.spoke l
    have hs' := A.spoke i
    simp only [hl,bridgeGraph_adj_cross] at hs
    rw [hi.1] at hs'
    have : G.Adj c r := by simpa using hs'
    exact False.elim (this.ne hs.1)
  · exact A.tips_injective (hi.2.trans hl.2.symm)

/-- Delete at most the one interrupted arm; all the other actual arm edges survive. -/
theorem retain_inl {c : V} {j : ℕ}
    (A : AlphaLabeling.Arms (bridgeGraph G H r w) (.inl c) (j+1))
    (hm : MatchingAwayFrom (bridgeGraph G H r w) (.inl c)) :
    Nonempty (AlphaLabeling.Arms G c j) := by
  classical
  let good := fun i => ∃ a b, A.middle i = Sum.inl a ∧ A.tip i = Sum.inl b
  obtain ⟨bad,hbad⟩ : ∃ bad : Fin (j+1), ∀ i, i ≠ bad → good i := by
    by_cases hh : ∃ i, ¬good i
    · obtain ⟨i,hi⟩ := hh
      refine ⟨i,fun l hl => ?_⟩
      by_contra hh
      exact hl (A.bad_inl_unique hm l i hh hi)
    · exact ⟨0,fun i _ => not_not.mp (not_exists.mp hh i)⟩
  have hg : ∀ i : Fin j, good (bad.succAbove i) :=
    fun i => hbad _ (Fin.succAbove_ne bad i)
  choose middle tip hm' ht' using hg
  refine ⟨{
    middle := middle
    tip := tip
    spoke := fun i => ?_
    outer := fun i => ?_
    tips_injective := ?_
    tip_ne_center := ?_ }⟩
  · have := A.spoke (bad.succAbove i)
    simpa only [hm',bridgeGraph_adj_inl] using this
  · have := A.outer (bad.succAbove i)
    simpa only [hm',ht',bridgeGraph_adj_inl] using this
  · intro i l hil
    apply Fin.succAbove_right_injective
    apply A.tips_injective
    rw [ht',ht',hil]
  · intro i hi
    apply A.tip_ne_center (bad.succAbove i)
    rw [ht',hi]

theorem retain_inr {c : W} {j : ℕ}
    (A : AlphaLabeling.Arms (bridgeGraph G H r w) (.inr c) (j+1))
    (hm : MatchingAwayFrom (bridgeGraph G H r w) (.inr c)) :
    Nonempty (AlphaLabeling.Arms H c j) := by
  exact (A.mapIso restrictedBridgeSwap).retain_inl (hm.mapIso restrictedBridgeSwap)

/-- When the bridge attaches at the center and the other component is a singleton,
no two-edge arm can leave the center's component. -/
theorem retain_all_inl {c : V} {j : ℕ}
    (A : AlphaLabeling.Arms (bridgeGraph G H c w) (.inl c) j)
    (single : ∀ x : W, x = w) : Nonempty (AlphaLabeling.Arms G c j) := by
  have hg : ∀ i, ∃ a b, A.middle i = Sum.inl a ∧ A.tip i = Sum.inl b := by
    intro i
    have ho := A.outer i
    have hn := A.tip_ne_center i
    cases ha : A.middle i with
    | inl a =>
      cases hb : A.tip i with
      | inl b => exact ⟨a,b,rfl,rfl⟩
      | inr b =>
        simp only [ha,hb,bridgeGraph_adj_cross] at ho
        have hs := A.spoke i
        rw [ha,ho.1] at hs
        exact False.elim (hs.ne rfl)
    | inr a =>
      cases hb : A.tip i with
      | inl b =>
        simp only [ha,hb,bridgeGraph_adj_cross'] at ho
        exact False.elim (hn (hb.trans (congrArg Sum.inl ho.1)))
      | inr b =>
        simp only [ha,hb,bridgeGraph_adj_inr] at ho
        exact False.elim (ho.ne ((single a).trans (single b).symm))
  choose middle tip hm' ht' using hg
  refine ⟨{
    middle := middle
    tip := tip
    spoke := fun i => ?_
    outer := fun i => ?_
    tips_injective := ?_
    tip_ne_center := ?_ }⟩
  · have := A.spoke i
    simpa only [hm',bridgeGraph_adj_inl] using this
  · have := A.outer i
    simpa only [hm',ht',bridgeGraph_adj_inl] using this
  · intro i l hil
    apply A.tips_injective
    rw [ht',ht',hil]
  · intro i hi
    apply A.tip_ne_center i
    rw [ht',hi]

end AlphaLabeling.Arms
end ExactPath
