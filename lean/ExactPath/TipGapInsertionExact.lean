import ExactPath.TipGapWitness

/-! The numerical insertion tests are equivalent to actual graceful labelings,
including bijectivity of every literal inserted-rank map. -/
namespace ExactPath.TipGap
open RegularGap

theorem openRank_injective (h : ℕ) : Function.Injective (openRank h) := by
  intro x y he
  unfold openRank at he
  split_ifs at he <;> omega

theorem openRank_ne (h v : ℕ) : openRank h v ≠ h := by
  unfold openRank
  split_ifs <;> omega

noncomputable def oneEdgeEquiv : Fin 10 ≃ oneGraph.edgeSet :=
  Equiv.ofBijective (fun i => ⟨oneEdge i,oneEdge_mem i⟩) ⟨
    fun _ _ h => oneEdge_injective (congrArg Subtype.val h), by
    rintro ⟨e,he⟩
    rw [oneGraph,SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨i,hi⟩ := he.1
    exact ⟨i,Subtype.ext hi⟩⟩

def oneRankMap (f : Fin 10 ≃ Fin 10) (h : Fin 11) (v : Fin 11) : Fin 11 :=
  ⟨oneRank f h v,by
    unfold oneRank
    split_ifs with hv
    · have := (f ⟨v.val,hv⟩).isLt
      unfold openRank
      split_ifs <;> omega
    · exact h.isLt⟩

theorem oneRankMap_injective (f : Fin 10 ≃ Fin 10) (h : Fin 11) :
    Function.Injective (oneRankMap f h) := by
  intro u v he
  have hh := congrArg Fin.val he
  change oneRank f h u = oneRank f h v at hh
  by_cases hu : u.val < 10 <;> by_cases hv : v.val < 10
  · simp only [oneRank,dif_pos hu,dif_pos hv] at hh
    have hf := f.injective (Fin.ext (openRank_injective h hh))
    apply Fin.ext
    exact congrArg (fun z : Fin 10 => z.val) hf
  · simp only [oneRank,dif_pos hu,dif_neg hv] at hh
    exact False.elim (openRank_ne h _ hh)
  · simp only [oneRank,dif_neg hu,dif_pos hv] at hh
    exact False.elim (openRank_ne h _ hh.symm)
  · apply Fin.ext
    have := u.isLt
    have := v.isLt
    omega

noncomputable def oneRankEquiv (f : Fin 10 ≃ Fin 10) (h : Fin 11) : Fin 11 ≃ Fin 11 :=
  Equiv.ofBijective (oneRankMap f h) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨oneRankMap_injective f h,rfl⟩)

theorem first_test_iff_graceful (f : Fin 10 ≃ Fin 10) (h : Fin 11) :
    (firstLengths (coreOf f) h).Nodup ↔
      ∃ F : GracefulLabeling oneGraph 10, ∀ v, (F.label v).val = oneRank f h v := by
  constructor
  · intro hn
    have hc : Nat.card oneGraph.edgeSet = 10 := by rw [← Nat.card_congr oneEdgeEquiv]; simp
    have hg : IsGracefulOrder oneGraph (oneRankEquiv f h) := by
      apply (isGracefulOrder_iff_length_injective _ hc).mpr
      have hi := (firstLengths_perm f h).nodup_iff.mp hn
      rw [List.nodup_ofFn] at hi
      intro e e' he
      obtain ⟨i,rfl⟩ := oneEdgeEquiv.surjective e
      obtain ⟨j,rfl⟩ := oneEdgeEquiv.surjective e'
      exact congrArg oneEdgeEquiv (hi he)
    obtain ⟨F,hF⟩ := hg
    exact ⟨F,by intro v; rw [hF]; rfl⟩
  · rintro ⟨F,hF⟩
    exact first_nodup_of_graceful f h F hF

theorem openTwo_injective (x y : ℕ) : Function.Injective (openTwo x y) :=
  (openRank_injective (max x y)).comp (openRank_injective (min x y))

theorem openTwo_avoids {x y : ℕ} (hxy : x ≠ y) (v : ℕ) :
    openTwo x y v ≠ x ∧ openTwo x y v ≠ y := by
  unfold openTwo openRank
  split_ifs <;> omega

def finalRankMap (f : Fin 10 ≃ Fin 10) (x y : Fin 12) (v : Fin 12) : Fin 12 :=
  ⟨finalRank f (openTwo x y) x y v,by
    unfold finalRank
    split_ifs with hv heq
    · have := (f ⟨v.val,hv⟩).isLt
      unfold openTwo openRank
      split_ifs <;> omega
    · exact x.isLt
    · exact y.isLt⟩

theorem finalRankMap_injective (f : Fin 10 ≃ Fin 10) (x y : Fin 12) (hxy : x ≠ y) :
    Function.Injective (finalRankMap f x y) := by
  have hval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  intro u v he
  have hh := congrArg Fin.val he
  change finalRank f (openTwo x y) x y u = finalRank f (openTwo x y) x y v at hh
  by_cases hu : u.val < 10 <;> by_cases hv : v.val < 10
  · simp only [finalRank,dif_pos hu,dif_pos hv] at hh
    have hf := f.injective (Fin.ext (openTwo_injective x y hh))
    apply Fin.ext
    exact congrArg (fun z : Fin 10 => z.val) hf
  · simp only [finalRank,dif_pos hu,dif_neg hv] at hh
    split_ifs at hh
    · exact False.elim ((openTwo_avoids hval _).1 hh)
    · exact False.elim ((openTwo_avoids hval _).2 hh)
  · simp only [finalRank,dif_neg hu,dif_pos hv] at hh
    split_ifs at hh
    · exact False.elim ((openTwo_avoids hval _).1 hh.symm)
    · exact False.elim ((openTwo_avoids hval _).2 hh.symm)
  · simp only [finalRank,dif_neg hu,dif_neg hv] at hh
    apply Fin.ext
    have := u.isLt
    have := v.isLt
    split_ifs at hh <;> omega

noncomputable def finalRankEquiv (f : Fin 10 ≃ Fin 10) (x y : Fin 12) (hxy : x ≠ y) :
    Fin 12 ≃ Fin 12 := Equiv.ofBijective (finalRankMap f x y)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨finalRankMap_injective f x y hxy,rfl⟩)

theorem joint_test_iff_graceful (f : Fin 10 ≃ Fin 10) (x y : Fin 12) (hxy : x ≠ y) :
    Joint (coreOf f) x y ↔
      ∃ F : GracefulLabeling twoGraph 11,
        ∀ v, (F.label v).val = finalRank f (openTwo x y) x y v := by
  constructor
  · intro hn
    have hc : Nat.card twoGraph.edgeSet = 11 := by rw [← Nat.card_congr twoEdgeEquiv]; simp
    have hg : IsGracefulOrder twoGraph (finalRankEquiv f x y hxy) := by
      apply (isGracefulOrder_iff_length_injective _ hc).mpr
      have hi := (finalLengths_perm f (openTwo x y) x y).nodup_iff.mp hn
      rw [List.nodup_ofFn] at hi
      intro e e' he
      obtain ⟨i,rfl⟩ := twoEdgeEquiv.surjective e
      obtain ⟨j,rfl⟩ := twoEdgeEquiv.surjective e'
      exact congrArg twoEdgeEquiv (hi he)
    obtain ⟨F,hF⟩ := hg
    exact ⟨F,by intro v; rw [hF]; rfl⟩
  · rintro ⟨F,hF⟩
    exact final_nodup_of_graceful f _ _ _ F hF

end ExactPath.TipGap
