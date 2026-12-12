import ExactPath.ValleyQuotientBalance
import ExactPath.ValleySubsequences

namespace ExactPath.ValleyPattern

 theorem forallTwo_last {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) (ha : a≠[]) (hb : b≠[]) : R (a.getLast ha) (b.getLast hb) := by
  induction h with
  | nil => exact (ha rfl).elim
  | @cons x y xs ys hxy h ih =>
    cases xs with
    | nil =>
      have hy : ys=[] := List.length_eq_zero_iff.mp (by simpa using h.length_eq.symm)
      subst ys
      exact hxy
    | cons x' xs =>
      have hy : ys≠[] := by intro hh; rw [hh] at h; have hh' := h.length_eq; simp at hh'
      simpa only [List.getLast_cons (by simp : x'::xs≠[]),List.getLast_cons hy] using ih (by simp) hy

/-- Duplicate the terminal numerical width without adding a graph arm. The
caller supplies precisely the original real arm list, not an extra oracle. -/
theorem real_valley_eventual_arm_list (as : List ℝ) (hne : as≠[])
    (hv : RealValleyList as) (hp : ∀a∈as,0<a) (m c : ℕ) :
    ∃N : ℕ,∀D≥N,∀(d left right : ℕ) (hl : 0<left) (hr : 0<right) (ss : List TrunkArmStep),
      List.Forall₂ (fun (a : ℝ) (k : ℕ)=>0≤a ∧ |(D:ℝ)*a-k|≤c)
        as (d/2::ss.map (fun s=>s.sideLength/2)) →
      TrunkHalfSlackGuards m ss → d/2≤(left+1)/2+m →
      (d/2::ss.map (fun s=>s.sideLength/2)).getLast (by simp)≤(right+1)/2+m →
      d%2=0 → left%2=0 → right%2=1 →
      (∀s∈ss,s.trunkLength%2=0 ∧ s.sideLength%2=0) →
      ∃n,∃F : AlphaLabeling (attachExterior
        (prescribedTrunk (plantJunction (initialExterior left hl) d) ss) right hr).graph n,
        2*F.cut=n+1 ∧ F.cut=(n+1)/2 := by
  cases as with
  | nil => exact (hne rfl).elim
  | cons a as =>
    have hv' := RealValleyWidths.append_last a as hv
    have hp' : ∀x∈a::(as++[(a::as).getLast (by simp)]),0<x := by
      intro x hx
      simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact hp _ (by simp)
      · exact hp x (List.mem_cons_of_mem a hx)
      · exact hp _ (List.getLast_mem _)
    obtain ⟨N,hN⟩ := real_valley_eventual_balanced_quotient a
      (as++[(a::as).getLast (by simp)]) m c hv' hp'
    refine ⟨N,?_⟩
    intro D hD d left right hl hr ss herr hg hleft hright hd hlp hrp hpar
    apply hN D hD d left right _ hl hr ss _ hg hleft hright hd hlp hrp hpar
    have ht := forallTwo_last herr (by simp) (by simp)
    simpa only [List.cons_append,List.append_assoc,List.append_nil] using
      List.rel_append herr (List.Forall₂.cons ht List.Forall₂.nil)

/-- Even approximating counts have controlled half-width errors with no
additional choice of rounding data. -/
theorem even_half_approximation (D k : ℕ) (a : ℝ) (he : k%2=0)
    (ha : |(D:ℝ)*a-k|≤1) : |(D:ℝ)*(a/2)-(k/2:ℕ)|≤1 := by
  have hk : 2*(k/2)=k := by omega
  have hk' : (2:ℝ)*(k/2:ℕ)=k := by exact_mod_cast hk
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  apply abs_le.mpr
  constructor <;> nlinarith

end ExactPath.ValleyPattern
