import ExactPath.DecoratedContractionGraph

namespace ExactPath.DecoratedContraction
open scoped BigOperators
universe u
variable {I : Type u} [DecidableEq I] {root : I}
    (central : {i : I // i≠root}) (k : {i : I // i≠root} → ℕ)
    (hk : ∀ e,3≤k e)

abbrev Piece := Σ e : {i : I // i≠root},Fin (k e)

/-- Root is the first central piece; each other seed is the last piece of its
incoming group. These locations depend only on fixed counts, never widths. -/
def seedPiece (i : I) : Piece k :=
  if hi : i=root then ⟨central,⟨0,by have := hk central; omega⟩⟩
  else ⟨⟨i,hi⟩,⟨k ⟨i,hi⟩-1,by have := hk ⟨i,hi⟩; omega⟩⟩

@[simp] theorem seedPiece_root : seedPiece central k hk root=
    ⟨central,⟨0,by have := hk central; omega⟩⟩ := by simp [seedPiece]

@[simp] theorem seedPiece_nonroot (e : {i : I // i≠root}) : seedPiece central k hk e.val=
    ⟨e,⟨k e-1,by have := hk e; omega⟩⟩ := by simp [seedPiece,e.property]

 theorem seedPiece_injective : Function.Injective (seedPiece central k hk) := by
  intro i j h
  by_cases hi : i=root
  · subst i
    by_cases hj : j=root
    · exact hj.symm
    · have he := congrArg Sigma.fst h
      have hn := congrArg (fun z : Piece k => z.2.val) h
      rw [seedPiece_root,seedPiece_nonroot central k hk ⟨j,hj⟩] at he hn
      dsimp only at he hn
      have hk' := hk ⟨j,hj⟩
      omega
  · by_cases hj : j=root
    · subst j
      have hn := congrArg (fun z : Piece k => z.2.val) h
      rw [seedPiece_nonroot central k hk ⟨i,hi⟩,seedPiece_root] at hn
      dsimp only at hn
      have hk' := hk ⟨i,hi⟩
      omega
    · have he := congrArg (fun z : Piece k => z.1.val) h
      simpa only [seedPiece,dif_neg hi,dif_neg hj] using he

/-- A literal ordinary piece remains in every group, even the central one
which has two seed marks. -/
def freePiece (e : {i : I // i≠root}) : Piece k :=
  ⟨e,⟨if e=central then 1 else 0,by have := hk e; split_ifs <;> omega⟩⟩

 theorem freePiece_not_seed (e : {i : I // i≠root}) (i : I) :
    freePiece central k hk e≠seedPiece central k hk i := by
  intro h
  have he := congrArg Sigma.fst h
  have hn := congrArg (fun z : Piece k => z.2.val) h
  by_cases hi : i=root
  · subst i
    rw [seedPiece_root] at he hn
    dsimp only [freePiece] at he hn
    simp [he] at hn
  · rw [seedPiece_nonroot central k hk ⟨i,hi⟩] at he hn
    dsimp only [freePiece] at he hn
    have hk' := hk ⟨i,hi⟩
    rw [he] at hn
    split_ifs at hn <;> omega

 theorem seedPiece_group (i : I) :
    (seedPiece central k hk i).1=if hi : i=root then central else ⟨i,hi⟩ := by
  unfold seedPiece
  split_ifs <;> rfl

 theorem seedPiece_in_group_iff (e : {i : I // i≠root}) (i : I) :
    (seedPiece central k hk i).1=e ↔ i=e.val ∨ (i=root ∧ e=central) := by
  rw [seedPiece_group]
  split_ifs with hi
  · subst i
    simp only [false_or, true_and, e.property.symm]
    exact eq_comm
  · constructor
    · intro he
      exact Or.inl (congrArg Subtype.val he)
    · rintro (he | ⟨he,_⟩)
      · exact Subtype.ext he
      · exact (hi he).elim

end ExactPath.DecoratedContraction
