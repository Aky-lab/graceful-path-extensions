import ExactPath.Basic

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- Removing the distinguished center leaves a matching and isolated vertices. -/
def MatchingAwayFrom (G : SimpleGraph V) (center : V) : Prop :=
  ∀ ⦃a b c⦄, a ≠ center → G.Adj a b → G.Adj a c →
    b ≠ center → c ≠ center → b = c

namespace AlphaLabeling

theorem exists_oriented_length (f : AlphaLabeling G n) {d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∃ a b, G.Adj a b ∧ (f.label a).val < f.cut ∧ f.cut ≤ (f.label b).val ∧
      (f.label b).val = (f.label a).val + d := by
  obtain ⟨e, he, _⟩ := f.toGracefulLabeling.unique_edge_length hd hdn
  obtain ⟨e, emem⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := emem
    change Nat.dist (f.label a).val (f.label b).val = d at he
    rcases f.cross hab with h | h
    · refine ⟨a,b,hab,h.1,h.2,?_⟩
      rw [Nat.dist_eq_sub_of_le (by omega)] at he
      omega
    · refine ⟨b,a,hab.symm,h.1,h.2,?_⟩
      rw [Nat.dist_eq_sub_of_le_right (by omega)] at he
      omega

/-- In an alpha-labeled spider, a low center is at most two places below the cut.
This does not assume the graph is a tree or that its vertex type is concrete. -/
theorem cut_le_center_add_two (f : AlphaLabeling G n) (center : V)
    (hm : MatchingAwayFrom G center) :
    f.cut ≤ (f.label center).val + 2 := by
  by_contra h
  have hn : 2 ≤ n := by have := f.cut_le; omega
  obtain ⟨a,b,hab,ha,hb,hablen⟩ := f.exists_oriented_length (by omega : 1 ≤ 1) (by omega)
  obtain ⟨x,y,hxy,hx,hy,hxylen⟩ := f.exists_oriented_length (by omega : 1 ≤ 2) hn
  have ar : (f.label a).val = f.cut - 1 := by omega
  have br : (f.label b).val = f.cut := by omega
  have ac : a ≠ center := by intro hh; subst a; omega
  have bc : b ≠ center := by intro hh; subst b; omega
  have xc : x ≠ center := by intro hh; subst x; omega
  have yc : y ≠ center := by intro hh; subst y; omega
  have cases : (f.label x).val = (f.label a).val ∨
      (f.label y).val = (f.label b).val := by omega
  rcases cases with hh | hh
  · have eq := f.toGracefulLabeling.label_injective hh
    subst x
    have := hm ac hab hxy bc yc
    subst y
    omega
  · have eq := f.toGracefulLabeling.label_injective hh
    subst y
    have := hm bc hab.symm hxy.symm ac xc
    subst x
    omega

/-- Two-edge arms based at a center, with pairwise distinct endpoints away from it. -/
structure Arms (G : SimpleGraph V) (center : V) (j : ℕ) where
  middle : Fin j → V
  tip : Fin j → V
  spoke : ∀ i, G.Adj center (middle i)
  outer : ∀ i, G.Adj (middle i) (tip i)
  tips_injective : Function.Injective tip
  tip_ne_center : ∀ i, tip i ≠ center

theorem arms_cut_bound (f : AlphaLabeling G n) (center : V) {j : ℕ}
    (arms : Arms G center j) (hc : (f.label center).val < f.cut) :
    j + 1 ≤ f.cut := by
  have low : ∀ i, (f.label (arms.tip i)).val < f.cut := by
    intro i
    have h1 := f.cross (arms.spoke i)
    have h2 := f.cross (arms.outer i)
    omega
  let g : Option (Fin j) → Fin f.cut := fun i => match i with
    | none => ⟨(f.label center).val, hc⟩
    | some i => ⟨(f.label (arms.tip i)).val, low i⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hv := congrArg Fin.val hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hcb : center = arms.tip b := f.toGracefulLabeling.label_injective hv
        exact False.elim (arms.tip_ne_center b hcb.symm)
    | some a =>
      cases b with
      | none =>
        have hac : arms.tip a = center := f.toGracefulLabeling.label_injective hv
        exact False.elim (arms.tip_ne_center a hac)
      | some b =>
        congr 1
        exact arms.tips_injective (f.toGracefulLabeling.label_injective hv)
  have := Fintype.card_le_of_injective g hg
  simpa using this

/-- The alpha obstruction, uniform in the number of ordinary center leaves. -/
theorem arms_center_rank_bound (f : AlphaLabeling G n) (center : V) {j : ℕ}
    (hm : MatchingAwayFrom G center) (arms : Arms G center j)
    (hc : (f.label center).val < f.cut) :
    j ≤ (f.label center).val + 1 := by
  have := f.arms_cut_bound center arms hc
  have := f.cut_le_center_add_two center hm
  omega

theorem not_center_zero (f : AlphaLabeling G n) (center : V) {j : ℕ}
    (hm : MatchingAwayFrom G center) (arms : Arms G center j)
    (hj : 2 ≤ j) (hc : (f.label center).val = 0) : False := by
  have hlow : (f.label center).val < f.cut := by
    have := f.cross (arms.spoke ⟨0, by omega⟩)
    omega
  have := f.arms_center_rank_bound center hm arms hlow
  omega

theorem not_low_center_one (f : AlphaLabeling G n) (center : V) {j : ℕ}
    (hm : MatchingAwayFrom G center) (arms : Arms G center j)
    (hj : 3 ≤ j) (hc : (f.label center).val = 1)
    (hlow : (f.label center).val < f.cut) : False := by
  have := f.arms_center_rank_bound center hm arms hlow
  omega

end AlphaLabeling
end ExactPath
