import ExactPath.DecoratedContractionSeedFibers

namespace ExactPath.DecoratedContraction
open scoped BigOperators
variable {I : Type} [DecidableEq I] {root : I}
    (central : {i : I // i≠root}) (k : {i : I // i≠root} → ℕ) (hk : ∀e,3≤k e)
    (order : I → ℕ)

/-- Replacing one spine vertex by a seed of order s adds exactly s−1 vertices.
The central group has both the root charge and its child charge. -/
def seedExcess (e : {i : I // i≠root}) (j : Fin (k e)) : ℕ :=
  (if j.val+1=k e then order e.val-1 else 0)+
    (if e=central ∧ j.val=0 then order root-1 else 0)

include hk in
 theorem sum_seedExcess (e : {i : I // i≠root}) :
    (∑j,seedExcess central k order e j)=order e.val-1+
      (if e=central then order root-1 else 0) := by
  classical
  let last : Fin (k e) := ⟨k e-1,by have := hk e; omega⟩
  let first : Fin (k e) := ⟨0,by have := hk e; omega⟩
  have hl (j : Fin (k e)) : j.val+1=k e ↔ j=last := by
    have := j.isLt
    dsimp [last]
    rw [Fin.ext_iff]
    dsimp only
    omega
  have hf (j : Fin (k e)) : j.val=0 ↔ j=first := by rw [Fin.ext_iff]
  simp only [seedExcess,hl,hf,Finset.sum_add_distrib]
  by_cases he : e=central <;> simp [he]

/-- Physical widths after removing only the additional old seed vertices. -/
def spineWidths (width : ∀e,Fin (k e) → ℕ) (e : {i : I // i≠root}) (j : Fin (k e)) : ℕ :=
  width e j-seedExcess central k order e j

 theorem spineWidths_positive (width : ∀e,Fin (k e) → ℕ)
    (hwidth : ∀e j,seedExcess central k order e j<width e j) :
    ∀e j,0<spineWidths central k order width e j := by
  intro e j
  exact Nat.sub_pos_of_lt (hwidth e j)

include hk in
/-- Exact original group totals yield the singleton-spine totals required by
PacketContraction, with no extra total or isomorphism premise. -/
theorem spineWidths_group_sum (length : {i : I // i≠root} → ℕ)
    (width : ∀e,Fin (k e) → ℕ) (horder : ∀i,0<order i)
    (hwidth : ∀e j,seedExcess central k order e j≤width e j)
    (hsum : ∀e,(∑j,width e j)=length e+order e.val+(if e=central then order root else 0))
    (e : {i : I // i≠root}) :
    (∑j,spineWidths central k order width e j)=length e+1+(if e=central then 1 else 0) := by
  have heq : (∑j,spineWidths central k order width e j)+(∑j,seedExcess central k order e j)=∑j,width e j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact Nat.sub_add_cancel (hwidth e j)
  rw [sum_seedExcess central k hk order e,hsum e] at heq
  have hc := horder e.val
  have hr := horder root
  by_cases he : e=central
  · subst e
    simp only [if_true] at heq ⊢
    omega
  · simp only [he,if_false] at heq ⊢
    omega

end ExactPath.DecoratedContraction
