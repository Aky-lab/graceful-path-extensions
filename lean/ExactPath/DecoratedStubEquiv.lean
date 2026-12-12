import ExactPath.DecoratedStubMarks

namespace ExactPath.DecoratedStub
open DecoratedContraction
universe u v
variable {I : Type u} [DecidableEq I] {root : I}
    (central : {i : I // i≠root}) (V : I → Type v)
    (q : I → ℕ) (length : {i : I // i≠root} → ℕ)

def total (e : {i : I // i≠root}) := stubPrefix central q e+length e+q e.val

def vertexMap : Vertex (fun i => V i ⊕ Fin (q i)) length → Vertex V (total central q length)
  | .inl ⟨i,.inl x⟩ => .inl ⟨i,x⟩
  | .inl ⟨i,.inr j⟩ => if hi : i=root then
      .inr ⟨central,⟨j.val,by have hj := j.isLt; have hq := congrArg q hi; simp only [total,stubPrefix,ite_true]; omega⟩⟩
    else .inr ⟨⟨i,hi⟩,⟨stubPrefix central q ⟨i,hi⟩+length ⟨i,hi⟩+(q i-1-j.val),by
      have := j.isLt; dsimp [total]; omega⟩⟩
  | .inr ⟨e,j⟩ => .inr ⟨e,⟨stubPrefix central q e+j.val,by have := j.isLt; dsimp [total]; omega⟩⟩

def vertexInv : Vertex V (total central q length) → Vertex (fun i => V i ⊕ Fin (q i)) length
  | .inl ⟨i,x⟩ => .inl ⟨i,.inl x⟩
  | .inr ⟨e,j⟩ => if hpre : j.val<stubPrefix central q e then
      .inl ⟨root,.inr ⟨j.val,by
        unfold stubPrefix at hpre; split_ifs at hpre with he
        · exact hpre
        · omega⟩⟩
    else if hmid : j.val<stubPrefix central q e+length e then
      .inr ⟨e,⟨j.val-stubPrefix central q e,by omega⟩⟩
    else .inl ⟨e.val,.inr ⟨total central q length e-1-j.val,by
      have := j.isLt; dsimp [total] at *; omega⟩⟩

 theorem vertexInv_map (x : Vertex (fun i => V i ⊕ Fin (q i)) length) :
    vertexInv central V q length (vertexMap central V q length x)=x := by
  rcases x with ⟨i,x|j⟩ | ⟨e,j⟩
  · rfl
  · by_cases hi : i=root
    · subst i
      simp only [vertexMap,eq_self_iff_true,dite_true,vertexInv,stubPrefix,ite_true]
      have hj := j.isLt
      simp only [dif_pos hj]
    · simp only [vertexMap,dif_neg hi,vertexInv]
      have hj := j.isLt
      have hp : ¬stubPrefix central q ⟨i,hi⟩+length ⟨i,hi⟩+(q i-1-j.val)<stubPrefix central q ⟨i,hi⟩ := by omega
      have hm : ¬stubPrefix central q ⟨i,hi⟩+length ⟨i,hi⟩+(q i-1-j.val)<stubPrefix central q ⟨i,hi⟩+length ⟨i,hi⟩ := by omega
      simp only [dif_neg hp,dif_neg hm]
      congr 3
      apply Fin.ext
      dsimp [total]
      omega
  · simp only [vertexMap,vertexInv]
    have hp : ¬stubPrefix central q e+j.val<stubPrefix central q e := by omega
    have hm : stubPrefix central q e+j.val<stubPrefix central q e+length e := by have := j.isLt; omega
    simp only [dif_neg hp,dif_pos hm,Nat.add_sub_cancel_left]

 theorem vertexMap_inv (x : Vertex V (total central q length)) :
    vertexMap central V q length (vertexInv central V q length x)=x := by
  rcases x with ⟨i,x⟩ | ⟨e,j⟩
  · rfl
  · by_cases hp : j.val<stubPrefix central q e
    · have he : e=central := by unfold stubPrefix at hp; split_ifs at hp with he; exact he; omega
      subst e
      simp only [vertexInv,dif_pos hp,vertexMap,eq_self_iff_true,dite_true]
    · by_cases hm : j.val<stubPrefix central q e+length e
      · simp only [vertexInv,dif_neg hp,dif_pos hm,vertexMap]
        congr 2
        apply Fin.ext
        dsimp
        omega
      · simp only [vertexInv,dif_neg hp,dif_neg hm,vertexMap,dif_neg e.property]
        congr 2
        apply Fin.ext
        change stubPrefix central q e+length e+(q e.val-1-(total central q length e-1-j.val))=j.val
        have := j.isLt
        dsimp [total] at *
        omega

/-- The exact partition of each connector into its root stubPrefix, remaining
middle, and reversed child stub. Old vertices retain their original IDs. -/
def vertexEquiv : Vertex (fun i => V i ⊕ Fin (q i)) length ≃ Vertex V (total central q length) where
  toFun := vertexMap central V q length
  invFun := vertexInv central V q length
  left_inv := vertexInv_map central V q length
  right_inv := vertexMap_inv central V q length

end ExactPath.DecoratedStub
