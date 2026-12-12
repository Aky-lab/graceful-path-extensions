import ExactPath.RestrictedJoinArms

namespace ExactPath
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

namespace GracefulLabeling

def atRank (f : GracefulLabeling G n) (a : ℕ) (ha : a ≤ n) : V :=
  f.label.symm ⟨a,by omega⟩

@[simp] theorem atRank_val (f : GracefulLabeling G n) (a : ℕ) (ha : a ≤ n) :
    (f.label (f.atRank a ha)).val = a := by simp [atRank]

theorem largest_adj (f : GracefulLabeling G n) (hn : 1 ≤ n) :
    G.Adj (f.atRank 0 (by omega)) (f.atRank n le_rfl) := by
  obtain ⟨⟨e,he⟩,hl,_⟩ := f.unique_edge_length hn le_rfl
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha := (f.label a).isLt
    have hb := (f.label b).isLt
    change Nat.dist (f.label a).val (f.label b).val = n at hl
    have hh : ((f.label a).val = 0 ∧ (f.label b).val = n) ∨
        ((f.label b).val = 0 ∧ (f.label a).val = n) := by
      simp only [Nat.dist] at hl; omega
    have adj : G.Adj a b := he
    rcases hh with hh | hh
    · have ea : a = f.atRank 0 (by omega) := f.label_injective (by simpa using hh.1)
      have eb : b = f.atRank n le_rfl := f.label_injective (by simpa using hh.2)
      simpa [ea,eb] using adj
    · have eb : b = f.atRank 0 (by omega) := f.label_injective (by simpa using hh.1)
      have ea : a = f.atRank n le_rfl := f.label_injective (by simpa using hh.2)
      simpa [ea,eb] using adj.symm

theorem second_largest_adj (f : GracefulLabeling G n) (hn : 2 ≤ n) :
    G.Adj (f.atRank 0 (by omega)) (f.atRank (n-1) (by omega)) ∨
      G.Adj (f.atRank 1 (by omega)) (f.atRank n le_rfl) := by
  obtain ⟨⟨e,he⟩,hl,_⟩ := f.unique_edge_length (d := n-1) (by omega) (by omega)
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha := (f.label a).isLt
    have hb := (f.label b).isLt
    change Nat.dist (f.label a).val (f.label b).val = n-1 at hl
    have hh : ((f.label a).val = 0 ∧ (f.label b).val = n-1) ∨
        ((f.label b).val = 0 ∧ (f.label a).val = n-1) ∨
        ((f.label a).val = 1 ∧ (f.label b).val = n) ∨
        ((f.label b).val = 1 ∧ (f.label a).val = n) := by
      simp only [Nat.dist] at hl; omega
    have adj : G.Adj a b := he
    rcases hh with hh | hh | hh | hh
    · left
      convert adj using 1 <;> apply f.label_injective <;> simp [hh]
    · left
      convert adj.symm using 1 <;> apply f.label_injective <;> simp [hh]
    · right
      convert adj using 1 <;> apply f.label_injective <;> simp [hh]
    · right
      convert adj.symm using 1 <;> apply f.label_injective <;> simp [hh]

/-- The two largest differences force the spider center into the first or last two ranks. -/
theorem matching_center_rank (f : GracefulLabeling G n) (c : V)
    (hm : MatchingAwayFrom G c) :
    (f.label c).val ≤ 1 ∨ n ≤ (f.label c).val+1 := by
  by_contra h
  push Not at h
  have hn : 2 ≤ n := by omega
  have ne (a : ℕ) (ha : a ≤ n) (hc : a ≠ (f.label c).val) : f.atRank a ha ≠ c := by
    intro hh
    have := congrArg (fun v => (f.label v).val) hh
    simpa using hc (by simpa using this)
  have h0 := ne 0 (by omega) (by omega)
  have h1 := ne 1 (by omega) (by omega)
  have ht := ne n le_rfl (by omega)
  have hp := ne (n-1) (by omega) (by omega)
  have he := f.largest_adj (by omega)
  rcases f.second_largest_adj hn with hs | hs
  · have hh := hm h0 he hs ht hp
    have := congrArg (fun v => (f.label v).val) hh
    simp only [atRank_val] at this
    omega
  · have hh := hm ht he.symm hs.symm h0 h1
    have := congrArg (fun v => (f.label v).val) hh
    simp only [atRank_val] at this
    omega

/-- Center rank one forces the actual arm with ranks (1,n,0). -/
theorem center_one_forced_arm (f : GracefulLabeling G n) (c : V)
    (hm : MatchingAwayFrom G c) (hn : 3 ≤ n) (hc : (f.label c).val = 1) :
    G.Adj c (f.atRank n le_rfl) ∧
      G.Adj (f.atRank n le_rfl) (f.atRank 0 (by omega)) := by
  have he := f.largest_adj (by omega)
  refine ⟨?_,he.symm⟩
  rcases f.second_largest_adj (by omega) with hs | hs
  · have h0 : f.atRank 0 (by omega) ≠ c := by
      intro hh; have := congrArg (fun v => (f.label v).val) hh; simp only [atRank_val] at this; omega
    have ht : f.atRank n le_rfl ≠ c := by
      intro hh; have := congrArg (fun v => (f.label v).val) hh; simp only [atRank_val] at this; omega
    have hp : f.atRank (n-1) (by omega) ≠ c := by
      intro hh; have := congrArg (fun v => (f.label v).val) hh; simp only [atRank_val] at this; omega
    have hh := hm h0 he hs ht hp
    have := congrArg (fun v => (f.label v).val) hh
    simp only [atRank_val] at this
    omega
  · have hh : f.atRank 1 (by omega) = c := f.label_injective (by simpa using hc.symm)
    simpa [hh] using hs

end GracefulLabeling

namespace AlphaLabeling

theorem not_center_one (f : AlphaLabeling G n) (c : V) {j : ℕ}
    (hm : MatchingAwayFrom G c) (A : Arms G c j)
    (hj : 3 ≤ j) (hc : (f.label c).val = 1) : False := by
  by_cases hl : (f.label c).val < f.cut
  · exact f.not_low_center_one c hm A hj hc hl
  · have low : ∀ i, (f.label (A.middle i)).val = 0 := by
      intro i
      have := f.cross (A.spoke i)
      omega
    have hh : A.middle ⟨0,by omega⟩ = A.middle ⟨1,by omega⟩ :=
      f.toGracefulLabeling.label_injective (by dsimp; rw [low,low])
    have hh := A.middle_injective hm hh
    have : (0 : ℕ) = 1 := congrArg Fin.val hh
    omega

end AlphaLabeling
end ExactPath
