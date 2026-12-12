import ExactPath.ValleyPatternSourceGuards

namespace ExactPath.ValleyPattern
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (P : Spine G) (hT : G.IsTree)
include hT

 theorem spine_neighbor_cases (i : Fin (P.walk.length+1)) {y : V}
    (hy : G.Adj (P.walk.getVert i.val) y) :
    y = P.walk.getVert (i.val-1) ∨ y = P.walk.getVert (i.val+1) ∨
      ∃ v : P.Off, y = v.val ∧ P.attachment G v = P.walk.getVert i.val := by
  classical
  by_cases hp : y ∈ P.walk.support
  · obtain ⟨j,hj,hjl⟩ := P.walk.mem_support_iff_exists_getVert.mp hp
    have ha := (P.spine_adj_iff G hT i ⟨j,by omega⟩).mp (hj ▸ hy)
    dsimp at ha
    rcases ha with ha | ha
    · exact Or.inr (Or.inl (hj.symm.trans (congrArg P.walk.getVert ha.symm)))
    · exact Or.inl (hj.symm.trans (congrArg P.walk.getVert (by omega)))
  · exact Or.inr (Or.inr ⟨⟨y,hp⟩,rfl,(P.neighbor_eq_attachment G ⟨y,hp⟩ hy.symm).symm⟩)

/-- A spine with at most one actual pendant at each site is subcubic. -/
theorem degree_le_three_of_attachment_injective
    (distinct : Function.Injective (P.attachment G)) (x : V) : G.degree x ≤ 3 := by
  classical
  by_cases hx : x ∈ P.walk.support
  · obtain ⟨i,hi,hil⟩ := P.walk.mem_support_iff_exists_getVert.mp hx
    let j : Fin (P.walk.length+1) := ⟨i,by omega⟩
    by_cases ha : ∃ v : P.Off, P.attachment G v = x
    · obtain ⟨v,hv⟩ := ha
      have hs : G.neighborFinset x ⊆ {P.walk.getVert (i-1),P.walk.getVert (i+1),v.val} := by
        intro y hy
        have hy' : G.Adj (P.walk.getVert j.val) y := by simpa [j,hi] using hy
        rcases spine_neighbor_cases G P hT j hy' with hl | hr | ⟨w,rfl,hw⟩
        · simp [j] at hl
          simp [hl]
        · simp [j] at hr
          simp [hr]
        · have he : w = v := distinct (hw.trans (hi.trans hv.symm))
          simp [he]
      have hh := Finset.card_le_card hs
      have hb : ({P.walk.getVert (i-1),P.walk.getVert (i+1),v.val} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (by simpa using Finset.card_insert_le (P.walk.getVert (i+1)) {v.val}) 1)
      exact hh.trans hb
    · have hs : G.neighborFinset x ⊆ {P.walk.getVert (i-1),P.walk.getVert (i+1)} := by
        intro y hy
        have hy' : G.Adj (P.walk.getVert j.val) y := by simpa [j,hi] using hy
        rcases spine_neighbor_cases G P hT j hy' with hl | hr | ⟨w,rfl,hw⟩
        · simp [j] at hl
          simp [hl]
        · simp [j] at hr
          simp [hr]
        · exact (ha ⟨w,hw.trans hi⟩).elim
      have hh := Finset.card_le_card hs
      have hb : ({P.walk.getVert (i-1),P.walk.getVert (i+1)} : Finset V).card ≤ 2 := by simpa using Finset.card_insert_le (P.walk.getVert (i-1)) {P.walk.getVert (i+1)}
      have hh' : G.degree x ≤ 2 := hh.trans hb
      omega
  · let v : P.Off := ⟨x,hx⟩
    have hd : G.degree x = 1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      ⟨P.attachment G v,P.attachment_adj G v,fun y hy => P.neighbor_eq_attachment G v hy⟩
    omega

/-- A noncollapsed spine endpoint without a pendant is an actual leaf. -/
theorem left_degree_eq_one (hlen : 0 < P.walk.length)
    (hend : ∀ v : P.Off, P.attachment G v ≠ P.left) : G.degree P.left = 1 := by
  classical
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨P.walk.getVert 1,?_,?_⟩
  · simpa using P.walk.adj_getVert_succ (i := 0) hlen
  · intro y hy
    have hh : G.Adj (P.walk.getVert 0) y := by simpa using hy
    rcases spine_neighbor_cases G P hT ⟨0,by omega⟩ hh with hl | hr | ⟨v,rfl,hv⟩
    · have he : y = P.left := by simpa using hl
      exact (hy.ne he.symm).elim
    · simpa using hr
    · exact (hend v (by simpa using hv)).elim

end ExactPath.ValleyPattern
