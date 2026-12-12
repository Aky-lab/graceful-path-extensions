import ExactPath.ComparableSizeBaseline

/-! Parity allocation for compound pieces. Unlike the path-only allocation,
a group can contain several prescribed odd pieces. Only its sum modulo two is
fixed. All deficits below are exact signed integers. -/
namespace ExactPath.MultiscaleAllocation
open scoped BigOperators

/-- A group has an unmarked piece whenever its marked count is strictly
smaller than its total count. In particular, three pieces and at most two
compound pieces suffice for the central group. -/
theorem free_of_marked_card_lt {m q : ℕ} (name : Fin q → Fin m)
    (marked : Fin q → Prop) [DecidablePred marked]
    (hcard : ∀ g, (Finset.univ.filter (fun i => name i=g ∧ marked i)).card <
      (Finset.univ.filter (fun i => name i=g)).card) :
    ∀ g, ∃ i,name i=g ∧ ¬marked i := by
  classical
  intro g
  by_contra! h
  have hs : Finset.univ.filter (fun i => name i=g) ⊆
      Finset.univ.filter (fun i => name i=g ∧ marked i) := by
    intro i hi
    have hn : name i=g := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn,h i hn⟩
  exact (not_lt_of_ge (Finset.card_le_card hs)) (hcard g)

/-- Fix every marked parity and use one unmarked representative of each group
to obtain the required group parity. -/
theorem exists_marked_group_parity {m q : ℕ} (name : Fin q → Fin m)
    (marked : Fin q → Prop) (seedOrder : Fin q → ℕ) (S : Fin m → ℕ)
    (free : ∀ g, ∃ i, name i=g ∧ ¬marked i) :
    ∃ p : Fin q → ℕ, (∀ i,p i≤1) ∧
      (∀ i,marked i → p i=seedOrder i%2) ∧
      (∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2) := by
  classical
  choose rep hn hm using free
  let b : Fin q → ℕ := fun i => if marked i then seedOrder i%2 else 0
  let f : Fin m → ℕ := fun g => (S g + ∑ i,if name i=g then b i else 0)%2
  let a : Fin q → ℕ := fun i => if i=rep (name i) then f (name i) else 0
  have ha (g : Fin m) : (∑ i,if name i=g then a i else 0)=f g := by
    have he (i : Fin q) : (if name i=g then a i else 0)=
        if i=rep g then f g else 0 := by
      by_cases h : name i=g
      · simp [a,h]
      · have hi : i≠rep g := by intro hi; exact h (hi ▸ hn g)
        simp [h,hi]
    simp_rw [he]
    simp
  refine ⟨fun i => b i+a i,?_,?_,?_⟩
  · intro i
    by_cases h : i=rep (name i)
    · have hnot : ¬marked i := by rw [h]; exact hm _
      simp only [b,if_neg hnot,a,if_pos h,zero_add]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<2))
    · simp only [a,if_neg h,add_zero]
      dsimp [b]
      split
      · omega
      · omega
  · intro i hi
    have h : i≠rep (name i) := by intro he; apply hm (name i); rwa [← he]
    simp [b,hi,a,h]
  · intro g
    have he (i : Fin q) : (if name i=g then b i+a i else 0)=
        (if name i=g then b i else 0)+(if name i=g then a i else 0) := by split <;> simp_all
    simp_rw [he]
    rw [Finset.sum_add_distrib,ha]
    dsimp [f]
    omega

/-- The sum of all selected bits has the parity of the actual total. -/
theorem total_parity {m q : ℕ} (name : Fin q → Fin m)
    (p : Fin q → ℕ) (S : Fin m → ℕ)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2) :
    (∑ g,S g)%2=(∑ i,p i)%2 := by
  classical
  calc
    _ = (∑ g,S g%2)%2 := Finset.sum_nat_mod _ _ _
    _ = (∑ g,(∑ i,if name i=g then p i else 0)%2)%2 := by simp_rw [hpar]
    _ = (∑ g,∑ i,if name i=g then p i else 0)%2 := (Finset.sum_nat_mod _ _ _).symm
    _ = _ := by rw [Finset.sum_comm]; simp

/-- The exact natural paired budget, after preserving all compulsory bits. -/
def budget {m q : ℕ} (p : Fin q → ℕ) (S : Fin m → ℕ) : ℕ :=
  ((∑ g,S g)-(∑ i,p i))/2

/-- Exact global total for compound-compatible parity choices. -/
theorem total_exact {m q : ℕ} (name : Fin q → Fin m)
    (p : Fin q → ℕ) (S : Fin m → ℕ) (hq : 0<q)
    (hp : ∀ i,p i≤1) (hlarge : q≤∑ g,S g)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2) :
    (∑ i,PieceBaseline.size (budget p S) p i)=∑ g,S g := by
  apply PieceBaseline.total_target _ _ hq _ (total_parity name p S hpar)
  calc
    _ ≤ ∑ _i : Fin q,1 := Finset.sum_le_sum (fun i _ => hp i)
    _ = q := by simp
    _ ≤ _ := hlarge

/-- Half of the signed group discrepancy, with no natural subtraction. -/
def deficit {m q : ℕ} (name : Fin q → Fin m) (H : ℕ)
    (p : Fin q → ℕ) (S : Fin m → ℕ) (g : Fin m) : ℤ :=
  ((S g:ℤ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0))/2

/-- Group parity modulo two is enough for exact integer half-deficits, even
when the group's selected bit sum is larger than one. -/
theorem deficit_exact {m q : ℕ} (name : Fin q → Fin m) (H : ℕ)
    (p : Fin q → ℕ) (S : Fin m → ℕ)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2) (g : Fin m) :
    2*deficit name H p S g=(S g:ℤ)-
      (∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0) := by
  classical
  have he (i : Fin q) :
      (if name i=g then (PieceBaseline.size H p i:ℤ) else 0)=
      2*(if name i=g then (PieceBaseline.lower H i:ℤ) else 0)+
      (if name i=g then (p i:ℤ) else 0) := by
    split <;> simp [PieceBaseline.size,PieceBaseline.upper] <;> ring
  have hs : (∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0)=
      2*(∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)+
      (∑ i,if name i=g then (p i:ℤ) else 0) := by
    simp_rw [he]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hp' : (∑ i,if name i=g then (p i:ℤ) else 0)%2=(S g:ℤ)%2 := by
    exact_mod_cast hpar g
  dsimp [deficit]
  rw [hs]
  omega

/-- Exact total allocation forces the integer deficits to sum to zero. -/
theorem deficit_sum_zero {m q : ℕ} (name : Fin q → Fin m) (H : ℕ)
    (p : Fin q → ℕ) (S : Fin m → ℕ)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2)
    (htotal : (∑ i,PieceBaseline.size H p i)=∑ g,S g) :
    ∑ g,deficit name H p S g=0 := by
  classical
  have hd := Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun g _ => deficit_exact name H p S hpar g)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_comm] at hd
  simp at hd
  have ht : (∑ i,(PieceBaseline.size H p i:ℤ))=∑ g,(S g:ℤ) := by exact_mod_cast htotal
  rw [ht,sub_self] at hd
  omega

/-- The integer norm is precisely the real absolute half-error. -/
theorem deficit_norm_eq {m q : ℕ} (name : Fin q → Fin m) (H : ℕ)
    (p : Fin q → ℕ) (S : Fin m → ℕ)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2) :
    (∑ g,|(deficit name H p S g:ℝ)|)=
      (∑ g,|(S g:ℝ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℝ) else 0)|)/2 := by
  classical
  have he (g : Fin m) : 2*|(deficit name H p S g:ℝ)|=
      |(S g:ℝ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℝ) else 0)| := by
    have hd : 2*(deficit name H p S g:ℝ)=(S g:ℝ)-
        (∑ i,if name i=g then (PieceBaseline.size H p i:ℝ) else 0) := by
      exact_mod_cast deficit_exact name H p S hpar g
    rw [←hd,abs_mul]
    norm_num
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun g _ => he g)
  rw [←Finset.mul_sum] at hs
  linarith

/-- The same rounded near-mean allocation remains valid with several marked
pieces per group; only the definition of the paired budget changes. -/
theorem allocation_bounds {m q : ℕ} (name : Fin q → Fin m)
    (p : Fin q → ℕ) (S : Fin m → ℕ) (X e : ℝ)
    (hq : 0<q) (hp : ∀ i,p i≤1) (hlarge : q≤∑ g,S g)
    (hpar : ∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2)
    (herr : ∀ g,|(S g:ℝ)-(∑ i,if name i=g then (1:ℝ) else 0)*X|≤e) :
    let H := budget p S
    let W := H/q
    (∀ i,W≤PieceBaseline.lower H i ∧ PieceBaseline.lower H i≤W+2 ∧
      W≤PieceBaseline.upper H p i ∧ PieceBaseline.upper H p i≤W+2) ∧
    (∀ i,|(PieceBaseline.size H p i:ℝ)-(∑ g,(S g:ℝ))/(q:ℝ)|≤3) ∧
    (∑ g,|(deficit name H p S g:ℝ)|)≤(m:ℝ)*e+3*(q:ℝ) := by
  classical
  dsimp only
  have ht := total_exact name p S hq hp hlarge hpar
  have htr : (∑ g,(S g:ℝ))=∑ i,(PieceBaseline.size (budget p S) p i:ℝ) := by
    exact_mod_cast ht.symm
  refine ⟨PieceBaseline.band_bounds _ p hp,?_,?_⟩
  · have h := (baseline_size_mean_bounds (budget p S) p hq hp).2.2
    rwa [←htr] at h
  · rw [deficit_norm_eq name _ p S hpar]
    exact (baseline_actual_demands name _ p (fun g => (S g:ℝ)) X e hq hp htr herr).2

/-- A single free piece in every group suffices to preserve every compound
parity, allocate the exact total, and produce exact zero-sum integer demands. -/
theorem exists_exact_marked_allocation {m q : ℕ} (name : Fin q → Fin m)
    (marked : Fin q → Prop) (seedOrder : Fin q → ℕ) (S : Fin m → ℕ)
    (hq : 0<q) (hlarge : q≤∑ g,S g)
    (free : ∀ g, ∃ i, name i=g ∧ ¬marked i) :
    ∃ p : Fin q → ℕ, (∀ i,p i≤1) ∧
      (∀ i,marked i → p i=seedOrder i%2) ∧
      (∀ g,(∑ i,if name i=g then p i else 0)%2=S g%2) ∧
      (∑ i,PieceBaseline.size (budget p S) p i)=∑ g,S g ∧
      (∀ g,2*deficit name (budget p S) p S g=(S g:ℤ)-
        (∑ i,if name i=g then (PieceBaseline.size (budget p S) p i:ℤ) else 0)) ∧
      (∑ g,deficit name (budget p S) p S g)=0 := by
  obtain ⟨p,hp,hmarked,hpar⟩ := exists_marked_group_parity name marked seedOrder S free
  have ht := total_exact name p S hq hp hlarge hpar
  exact ⟨p,hp,hmarked,hpar,ht,deficit_exact name _ p S hpar,
    deficit_sum_zero name _ p S hpar ht⟩

end ExactPath.MultiscaleAllocation
