import ExactPath.PacketContractionTopology

namespace ExactPath.PacketContraction.Skeleton

variable (S : Skeleton) (n : S.Group → ℕ)

theorem neighbor_positions [DecidableEq S.Group] {e f : S.Group} {i : Fin (n e)} {j : Fin (n f)}
    (h : (S.graph n).Adj ⟨e,i⟩ ⟨f,j⟩) :
    if e=f then i.val+1=j.val ∨ j.val+1=i.val else j.val=0 ∨ j.val+1=n f := by
  split_ifs with he
  · rcases h with ⟨_,h⟩ | ⟨b,h,_⟩ | ⟨b,h,_⟩
    · exact h
    · exact (S.parent_ne _ _ _ h he.symm).elim
    · exact (S.parent_ne _ _ _ h he).elim
  · rcases h with ⟨h,_⟩ | ⟨b,_,_,h⟩ | ⟨b,_,h,_⟩
    · exact (he h).elim
    · exact Or.inl h
    · cases b <;> simp only [atEnd, Bool.false_eq_true, if_false, if_true] at h
      · exact Or.inl h
      · exact Or.inr h

/-- Each original group contributes at most two neighbors, including groups
attached to both ends. This bound does not require a labeling or tree premise. -/
theorem degree_le_twice_groups [Fintype S.Group]
    [DecidableRel (S.graph n).Adj] (x : Σ e, Fin (n e)) :
    (S.graph n).degree x ≤ 2 * Fintype.card S.Group := by
  classical
  let tag : (S.graph n).neighborSet x → S.Group × Bool := fun y =>
    (y.val.1, if x.1=y.val.1 then decide (y.val.2.val<x.2.val) else decide (y.val.2.val=0))
  have hinj : Function.Injective tag := by
    rintro ⟨⟨e,i⟩,hi⟩ ⟨⟨f,j⟩,hj⟩ h
    have hef : e=f := congrArg Prod.fst h
    subst f
    suffices hh : i=j by subst j; rfl
    apply Fin.ext
    have hb := congrArg Prod.snd h
    have hpi := S.neighbor_positions n hi
    have hpj := S.neighbor_positions n hj
    by_cases he : x.1=e
    · simp only [tag,he,if_true,decide_eq_decide] at hb
      simp only [he,if_true] at hpi hpj
      omega
    · simp only [tag,he,if_false,decide_eq_decide] at hb
      simp only [he,if_false] at hpi hpj
      omega
  have hc := Fintype.card_le_of_injective tag hinj
  rw [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_prod, Fintype.card_bool] at hc
  simpa [Nat.mul_comm] using hc

end ExactPath.PacketContraction.Skeleton
