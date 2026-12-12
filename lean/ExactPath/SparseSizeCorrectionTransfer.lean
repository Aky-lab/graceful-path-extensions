import ExactPath.SparseSizeCorrectionFlow

namespace ExactPath.SparseSizeCorrection
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet]

/-- Re-express the divergence in terms of one chosen orientation of each edge. -/
theorem oriented_divergence (L R : T.edgeSet → V)
    (hLR : ∀ e, s(L e,R e)=e.val) (f : V → V → ℤ)
    (hanti : ∀ a b, f a b = -f b a)
    (hsupp : ∀ a b, ¬T.Adj a b → f a b=0) (g : V) :
    (∑ e : T.edgeSet, ((if L e=g then f (L e) (R e) else 0) -
      (if R e=g then f (L e) (R e) else 0))) = ∑ h, f g h := by
  classical
  have hedge (e : T.edgeSet) :
      ((if L e=g then f (L e) (R e) else 0) -
      (if R e=g then f (L e) (R e) else 0)) =
      ∑ h : V, if s(g,h)=e.val then f g h else 0 := by
    have hne : L e ≠ R e := by
      have ha : T.Adj (L e) (R e) := by rw [← SimpleGraph.mem_edgeSet,hLR]; exact e.property
      exact ha.ne
    rw [← hLR]
    simp only [Sym2.eq_iff]
    by_cases hl : L e=g
    · subst g
      simp [hne,hne.symm]
    · by_cases hr : R e=g
      · subst g
        simp [hne,hne.symm,hanti (L e) (R e)]
      · simp [hl,hr,Ne.symm hl,Ne.symm hr]
  simp_rw [hedge]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hadj : T.Adj g h
  · let e : T.edgeSet := ⟨s(g,h),hadj⟩
    have heq (z : T.edgeSet) : s(g,h)=z.val ↔ z=e := by
      constructor
      · intro hz; exact Subtype.ext hz.symm
      · intro hz; subst z; rfl
    simp_rw [heq]
    simp
  · have heq (z : T.edgeSet) : s(g,h)≠z.val := by
      intro hz
      apply hadj
      rw [← SimpleGraph.mem_edgeSet,hz]
      exact z.property
    simp [heq,hsupp g h hadj]

/-- Potential supported at the one chosen boundary of each edge. -/
noncomputable def boundaryPotential (boundary : T.edgeSet → ℕ) (amount : T.edgeSet → ℤ) (j : ℕ) : ℤ :=
  ∑ e, if boundary e+1=j then amount e else 0

theorem boundaryPotential_at (boundary : T.edgeSet → ℕ) (amount : T.edgeSet → ℤ)
    (hi : Function.Injective boundary) (e : T.edgeSet) :
    boundaryPotential boundary amount (boundary e+1) = amount e := by
  classical
  unfold boundaryPotential
  have hh (z : T.edgeSet) : boundary z+1=boundary e+1 ↔ z=e := by
    constructor
    · intro h; apply hi; omega
    · rintro rfl; rfl
  simp_rw [hh]
  simp

theorem boundaryPotential_zero (boundary : T.edgeSet → ℕ) (amount : T.edgeSet → ℤ)
    (j : ℕ) (hj : ∀ e, boundary e+1 ≠ j) : boundaryPotential boundary amount j=0 := by
  classical
  simp [boundaryPotential,hj]

theorem boundaryPotential_abs_le (boundary : T.edgeSet → ℕ) (amount : T.edgeSet → ℤ)
    (hi : Function.Injective boundary) (D : ℤ) (hD : 0≤D)
    (ha : ∀ e, |amount e|≤D) (j : ℕ) : |boundaryPotential boundary amount j|≤D := by
  classical
  by_cases hj : ∃ e, boundary e+1=j
  · obtain ⟨e,rfl⟩ := hj
    rw [boundaryPotential_at boundary amount hi]
    exact ha e
  · rw [boundaryPotential_zero boundary amount j (by simpa using hj)]
    simpa using hD

theorem widthChange_boundaryPotential (boundary : T.edgeSet → ℕ)
    (amount : T.edgeSet → ℤ) (k : ℕ) :
    widthChange (boundaryPotential boundary amount) k =
      ∑ e, ((if boundary e=k then amount e else 0) -
        (if boundary e+1=k then amount e else 0)) := by
  simp only [widthChange,boundaryPotential,Finset.sum_sub_distrib,Nat.add_right_cancel_iff]

theorem group_widthChange (boundary : T.edgeSet → ℕ) (amount : T.edgeSet → ℤ)
    (name : ℕ → V) (q : ℕ) (hb : ∀ e, boundary e<q) (g : V) :
    (∑ k ∈ Finset.range (q+1), if name k=g then
      widthChange (boundaryPotential boundary amount) k else 0) =
    ∑ e, ((if name (boundary e)=g then amount e else 0) -
      (if name (boundary e+1)=g then amount e else 0)) := by
  classical
  have he (k : ℕ) : (if name k=g then
      widthChange (boundaryPotential boundary amount) k else 0) =
      ∑ e, ((if boundary e=k then (if name k=g then amount e else 0) else 0) -
        (if boundary e+1=k then (if name k=g then amount e else 0) else 0)) := by
    by_cases h : name k=g
    · simp only [h,ite_true,widthChange_boundaryPotential]
    · simp [h]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq]
  have h0 : boundary e ∈ Finset.range (q+1) := Finset.mem_range.mpr (by have := hb e; omega)
  have h1 : boundary e+1 ∈ Finset.range (q+1) := Finset.mem_range.mpr (by have := hb e; omega)
  simp [h0,h1]

/-- Full adjacent-boundary correction: the potential, sparse actual boundary
set, exact group totals, and capacity bound are all constructed from the sequence. -/
theorem exists_sparse_correction (name : ℕ → V) (q : ℕ)
    (covers : ∀ g, ∃ k ≤ q, name k=g) (d : V → ℤ) (hd : ∑ g, d g=0) :
    ∃ (c : ℕ → ℤ) (S : Finset ℕ),
      S.card+1=Fintype.card V ∧
      (∀ k ∈ S, 0<k ∧ k≤q) ∧
      c 0=0 ∧ c (q+1)=0 ∧
      (∀ k, c k≠0 → k ∈ S) ∧
      (∀ k, |c k|≤∑ g, |d g|) ∧
      (∀ g, (∑ k ∈ Finset.range (q+1), if name k=g then widthChange c k else 0)=d g) := by
  classical
  obtain ⟨T,b,f,S,hT,hi,hb,hS,hcard,hanti,hsupp,hdiv,hcap⟩ :=
    exists_sparse_routing name q covers d hd
  let a : T.edgeSet → ℤ := fun e => f (name (b e)) (name (b e+1))
  let c := boundaryPotential b a
  let S' := S.image (fun k => k+1)
  have hc0 : c 0=0 := boundaryPotential_zero b a 0 (by intro e; omega)
  have hcq : c (q+1)=0 := boundaryPotential_zero b a (q+1) (by intro e; have := (hb e).1; omega)
  have hsup : ∀ k, c k≠0 → k ∈ S' := by
    intro k hk
    by_contra h
    apply hk
    apply boundaryPotential_zero
    intro e he
    apply h
    exact Finset.mem_image.mpr ⟨b e,(hS _).mpr ⟨e,rfl⟩,he⟩
  refine ⟨c,S',?_,?_,hc0,hcq,hsup,?_,?_⟩
  · dsimp [S']
    rw [Finset.card_image_of_injective _ (by intro x y h; exact Nat.add_right_cancel h)]
    exact hcard
  · intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨e,rfl⟩ := (hS j).mp hj
    have := (hb e).1
    omega
  · intro k
    apply boundaryPotential_abs_le b a hi _ (Finset.sum_nonneg (by intro g hg; exact abs_nonneg _))
    intro e
    exact hcap _ _
  · intro g
    rw [group_widthChange b a name q (fun e => (hb e).1)]
    change (∑ e : T.edgeSet, ((if name (b e)=g then f (name (b e)) (name (b e+1)) else 0)-
      (if name (b e+1)=g then f (name (b e)) (name (b e+1)) else 0)))=d g
    rw [oriented_divergence (fun e => name (b e)) (fun e => name (b e+1))
      (fun e => (hb e).2) f hanti hsupp g,hdiv]

end ExactPath.SparseSizeCorrection
