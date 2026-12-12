import ExactPath.RestrictedJoinStarGraceful

namespace ExactPath
universe u
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}

/-- All-crossing is checked on actual outer edges, with no syntactic certificate
or prior decomposition requirement for the outer alpha base. -/
theorem RestrictedJoin.allCrossingStep (f : GracefulLabeling G n)
    (g : GracefulLabeling H m) (p : ℕ) (hp : p ≤ m+1)
    (r : V) (w : W) (tree : H.IsTree)
    (cross : ∀ e : H.edgeSet, edgeCrossesGap (fun x => (g.label x).val) p e.val)
    (F : GracefulLabeling (bridgeGraph G H r w) (n+m+1))
    (order : F.label = intervalLabel f g p hp) (inner : RestrictedJoin G f) :
    RestrictedJoin (bridgeGraph G H r w) F := by
  let alpha : AlphaLabeling H m := {
    toGracefulLabeling := g
    cut := p
    cut_le := hp
    cross := by
      intro x y hxy
      exact cross ⟨s(x,y),hxy⟩ }
  exact .join f alpha r w tree F order inner

/-- The inductive semantics always denotes actual trees. -/
theorem RestrictedJoin.isTree {f : GracefulLabeling G n} (h : RestrictedJoin G f) :
    G.IsTree := by
  induction h with
  | alpha f tree => exact tree
  | join f g r w tree F order inner ih =>
    letI := Fintype.ofEquiv _ f.label.symm
    letI := Fintype.ofEquiv _ g.label.symm
    exact bridgeGraph_isTree_finite _ _ r w ih tree
  | transport e f built ih => exact e.isTree_iff.mpr ih
  | reflect f built ih => exact ih

namespace RestrictedStar
open Vertex

/-- The note's alpha restrictions, uniformly in the count of ordinary leaves. -/
theorem alpha_not_center_zero {k d n : ℕ} (hk : 2 ≤ k)
    (f : AlphaLabeling (graph k d) n) : (f.label center).val ≠ 0 :=
  f.not_center_zero center (matching k d) (arms k d) hk

theorem alpha_not_center_one {k d n : ℕ} (hk : 3 ≤ k)
    (f : AlphaLabeling (graph k d) n) : (f.label center).val ≠ 1 :=
  f.not_center_one center (matching k d) (arms k d) hk

theorem order_size {k d n : ℕ} (f : GracefulLabeling (graph k d) n) : n = 2*k+d := by
  have := f.card_vertices
  rw [card_vertices] at this
  omega

/-- In `S_k`, center rank one forces one of its literal arms to have ranks (1,2k,0). -/
theorem center_one_arm {k : ℕ} (hk : 2 ≤ k) (f : GracefulLabeling (S k) (2*k))
    (hc : (f.label center).val = 1) :
    ∃ i, (f.label (middle i)).val = 2*k ∧ (f.label (tip i)).val = 0 := by
  have forced := f.center_one_forced_arm center (matching k 0) (by omega) hc
  generalize hh : f.atRank (2*k) le_rfl = high at forced
  generalize hl : f.atRank 0 (by omega) = low at forced
  have highrank : (f.label high).val = 2*k := by rw [←hh]; simp
  have lowrank : (f.label low).val = 0 := by rw [←hl]; simp
  cases high with
  | center => change False ∧ _ at forced; exact False.elim forced.1
  | middle i =>
    cases low with
    | center => omega
    | middle j => change True ∧ False at forced; exact False.elim forced.2
    | tip j =>
      have ij : i = j := forced.2
      subst j
      exact ⟨i,highrank,lowrank⟩
    | leaf j => exact j.elim0
  | tip i => change False ∧ _ at forced; exact False.elim forced.1
  | leaf i => exact i.elim0

end RestrictedStar
end ExactPath
