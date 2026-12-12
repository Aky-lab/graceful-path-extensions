import ExactPath.QuotientPacketDepth
import ExactPath.ComparableSizeDrift

namespace ExactPath.ComparablePacketGeometry
open scoped BigOperators
open QuotientPacket SparseSizeCorrection

variable {I : Type*} {Q : SimpleGraph I} {h : ℕ} (g : GracefulLabeling Q h)

/-- The two physical blocks of every actual quotient vertex partition the
literal physical block positions, with no repeated or missing start. -/
noncomputable def physicalBlockEquiv : I ⊕ I ≃ Fin (2*(h+1)) :=
  Equiv.ofBijective (Sum.elim (evenBlock g) (oddBlock g)) (by
    constructor
    · intro x y he
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          apply congrArg Sum.inl
          apply g.label.injective
          apply Fin.ext
          have hh := congrArg Fin.val he
          simp only [Sum.elim_inl,evenBlock] at hh
          omega
        | inr y =>
          have hh := congrArg Fin.val he
          have hx := (g.label x).isLt
          have hy := (g.label y).isLt
          simp only [Sum.elim_inl,Sum.elim_inr,evenBlock,oddBlock] at hh
          omega
      | inr x =>
        cases y with
        | inl y =>
          have hh := congrArg Fin.val he
          have hx := (g.label x).isLt
          have hy := (g.label y).isLt
          simp only [Sum.elim_inl,Sum.elim_inr,evenBlock,oddBlock] at hh
          omega
        | inr y =>
          apply congrArg Sum.inr
          apply g.label.injective
          apply Fin.ext
          have hh := congrArg Fin.val he
          have hx := (g.label x).isLt
          have hy := (g.label y).isLt
          simp only [Sum.elim_inr,oddBlock] at hh
          omega
    · intro j
      by_cases hj : j.val%2=0
      · let k : Fin (h+1) := ⟨j.val/2,by have := j.isLt; omega⟩
        refine ⟨Sum.inl (g.label.symm k),?_⟩
        apply Fin.ext
        simp only [Sum.elim_inl,evenBlock,Equiv.apply_symm_apply]
        dsimp [k]
        omega
      · let k : Fin (h+1) := ⟨(2*h+1-j.val)/2,by have := j.isLt; omega⟩
        refine ⟨Sum.inr (g.label.symm k),?_⟩
        apply Fin.ext
        simp only [Sum.elim_inr,oddBlock,Equiv.apply_symm_apply]
        dsimp [k]
        have := j.isLt
        omega)

@[simp] theorem physicalBlockEquiv_inl (v : I) :
    physicalBlockEquiv g (.inl v)=evenBlock g v := rfl
@[simp] theorem physicalBlockEquiv_inr (v : I) :
    physicalBlockEquiv g (.inr v)=oddBlock g v := rfl

/-- Literal sum of all complementary physical starts. -/
theorem sum_physical_blocks [Fintype I] (a : ℕ → ℤ) :
    (∑ v : I,(a (evenBlock g v).val+a (oddBlock g v).val))=
      ∑ j∈Finset.range (2*(h+1)),a j := by
  classical
  have hh := (physicalBlockEquiv g).sum_comp (fun j => a j.val)
  simp only [Fintype.sum_sum_type,physicalBlockEquiv_inl,physicalBlockEquiv_inr] at hh
  rw [Finset.sum_add_distrib]
  exact hh.trans (Fin.sum_univ_eq_sum_range a _)

 theorem sum_depths [Fintype I] (a : ℕ → ℤ) :
    (∑ v : I,a (depth g v).val)=∑ j∈Finset.range (h+1),a j := by
  exact ((depth g).sum_comp (fun j => a j.val)).trans (Fin.sum_univ_eq_sum_range a _)

/-- Each literal vacancy cut is used once; the outermost zero suffix need not
be charged. -/
theorem sum_vacancy_changes [Fintype Q.edgeSet] (a : ℕ → ℤ) (ha : 0≤a 0) :
    (∑ e : Q.edgeSet,a ((vacancyCut g e).val+1))≤
      ∑ j∈Finset.range (h+1),a j := by
  classical
  have hh := (vacancyAssignment g).sum_comp (fun j => a (j.val+1))
  simp only [vacancyAssignment_apply] at hh
  rw [hh]
  have hs := Fin.sum_univ_succ (fun j : Fin (h+1) => a j.val)
  simp only [Fin.val_zero,Fin.val_succ] at hs
  rw [← Fin.sum_univ_eq_sum_range a _,hs]
  omega

end ExactPath.ComparablePacketGeometry
