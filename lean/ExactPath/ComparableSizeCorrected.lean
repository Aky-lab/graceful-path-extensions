import ExactPath.ComparableSizeAllocation
import ExactPath.SparseSizeCorrectionBounds

namespace ExactPath
open scoped BigOperators
open SparseSizeCorrection

/-- Actual natural widths after a sparse, parity-preserving correction. -/
structure CorrectedComparableBaseline {m q : ℕ} (name : Fin q → Fin m)
    (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℕ) (d : Fin m → ℤ) where
  c : ℕ → ℤ
  boundary_zero : c 0=0
  boundary_end : c q=0
  prefix_bound : ∀ k,|c k|≤∑ g,|d g|
  lower : Fin q → ℕ
  upper : Fin q → ℕ
  lower_eq : ∀ i,(lower i:ℤ)=(PieceBaseline.lower H i:ℤ)+widthChange c i.val
  upper_eq : ∀ i,(upper i:ℤ)=(PieceBaseline.upper H p i:ℤ)+widthChange c i.val
  positive : ∀ i,0<lower i
  band_difference : ∀ i,upper i=lower i+p i
  group_total : ∀ g,(∑ i,if name i=g then lower i+upper i else 0)=S g
  parity : ∀ i,(lower i+upper i)%2=p i%2
  width_bound : ∀ k,|widthChange c k|≤2*(∑ g,|d g|)
  prefix_eq : ∀ k,(∑ i∈Finset.range k,widthChange c i)=c k
  change_card : ((Finset.range q).filter (fun k => widthChange c k≠0)).card≤2*(m-1)
  start_card : ((Finset.range (2*q)).filter (fun j => blockStartChange c q j≠0)).card≤2*(m-1)
  start_bound : ∀ j,|blockStartChange c q j|≤∑ g,|d g|
  suffix_card : ((Finset.range q).filter (fun k => suffixChange c q k≠0)).card≤m-1
  suffix_bound : ∀ k,|suffixChange c q k|≤2*(∑ g,|d g|)

/-- The generous sufficient inequality leaves room for every signed correction. -/
theorem comparable_width_reserve (m q W : ℕ) (d : Fin m → ℤ)
    (hw : 100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤W) :
    2*(∑ g,|d g|)+1≤(W:ℤ) := by
  have hd : (0:ℝ)≤∑ g,|(d g:ℝ)| := Finset.sum_nonneg (fun g _ => abs_nonneg _)
  have hm : (1:ℝ)≤((m:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hq : (1:ℝ)≤((q:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) q]
  have hh := mul_le_mul_of_nonneg_right hm hd
  have hr : 2*(∑ g,|(d g:ℝ)|)+1≤(W:ℝ) := by nlinarith
  exact_mod_cast hr

/-- Apply sparse correction to the actual integer deficits, then convert the
strictly positive signed widths back to natural widths without truncation. -/
theorem exists_corrected_comparable_baseline {m q : ℕ} (hq : 0<q)
    (name : Fin q → Fin m) (covers : Function.Surjective name)
    (H : ℕ) (p : Fin q → ℕ) (S : Fin m → ℕ) (d : Fin m → ℤ)
    (hdef : ∀ g,2*d g=(S g:ℤ)-(∑ i,if name i=g then (PieceBaseline.size H p i:ℤ) else 0))
    (hd : ∑ g,d g=0)
    (hw : 100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤(H/q:ℕ)) :
    Nonempty (CorrectedComparableBaseline name H p S d) := by
  classical
  let nname : ℕ → Fin m := fun k => name ⟨k%q,Nat.mod_lt k hq⟩
  have hname (i : Fin q) : nname i.val=name i := by
    simp only [nname,Nat.mod_eq_of_lt i.isLt]
  have hcovers : ∀ g,∃ k≤q-1,nname k=g := by
    intro g
    obtain ⟨i,hi⟩ := covers g
    exact ⟨i.val,by omega,(hname i).trans hi⟩
  obtain ⟨c,T,hT,hproper,h0,hend,hgroup,hchange,hbound,hprefix,hsupp,hcap,
    hstart,hstartbound,hsuffix,hsuffixbound⟩ :=
    exists_sparse_size_correction nname (q-1) hcovers d hd
  have hqeq : q-1+1=q := by omega
  simp only [hqeq,Fintype.card_fin] at hend hgroup hchange hstart hstartbound hsuffix hsuffixbound
  have hg (g : Fin m) : (∑ i : Fin q,if name i=g then widthChange c i.val else 0)=d g := by
    calc
      _ = ∑ i : Fin q,if nname i.val=g then widthChange c i.val else 0 := by simp_rw [hname]
      _ = _ := (Fin.sum_univ_eq_sum_range (fun j => if nname j=g then widthChange c j else 0) q).trans (hgroup g)
  have hreserve := comparable_width_reserve m q (H/q) d hw
  have hlpos (i : Fin q) : 0<(PieceBaseline.lower H i:ℤ)+widthChange c i.val := by
    have hl : (H/q:ℤ)≤(PieceBaseline.lower H i:ℤ) := by
      change ((H/q:ℕ):ℤ)≤(PieceBaseline.lower H i:ℤ)
      exact_mod_cast (show H/q≤PieceBaseline.lower H i by simp [PieceBaseline.lower])
    have hb := (abs_le.mp (hbound i.val)).1
    omega
  have hup (i : Fin q) : (PieceBaseline.upper H p i:ℤ)=
      (PieceBaseline.lower H i:ℤ)+(p i:ℤ) := by simp [PieceBaseline.upper]
  have hupos (i : Fin q) : 0<(PieceBaseline.upper H p i:ℤ)+widthChange c i.val := by
    rw [hup]
    have := hlpos i
    have := Nat.cast_nonneg (α:=ℤ) (p i)
    omega
  let lo : Fin q → ℕ := fun i => ((PieceBaseline.lower H i:ℤ)+widthChange c i.val).toNat
  let up : Fin q → ℕ := fun i => ((PieceBaseline.upper H p i:ℤ)+widthChange c i.val).toNat
  have hlo (i : Fin q) : (lo i:ℤ)=(PieceBaseline.lower H i:ℤ)+widthChange c i.val :=
    Int.toNat_of_nonneg (hlpos i).le
  have hu (i : Fin q) : (up i:ℤ)=(PieceBaseline.upper H p i:ℤ)+widthChange c i.val :=
    Int.toNat_of_nonneg (hupos i).le
  have hdiff (i : Fin q) : up i=lo i+p i := by
    have he : (up i:ℤ)=(lo i:ℤ)+(p i:ℤ) := by rw [hu,hlo,hup]; ring
    exact_mod_cast he
  have htotal (g : Fin m) : (∑ i,if name i=g then lo i+up i else 0)=S g := by
    have hpoint (i : Fin q) :
        (if name i=g then ((lo i:ℤ)+(up i:ℤ)) else 0)=
        (if name i=g then (PieceBaseline.size H p i:ℤ) else 0)+
        2*(if name i=g then widthChange c i.val else 0) := by
      by_cases hn : name i=g
      · simp only [if_pos hn,hlo,hu,PieceBaseline.size,Nat.cast_add]
        ring
      · simp [hn]
    have ht : (∑ i,if name i=g then ((lo i:ℤ)+(up i:ℤ)) else 0)=(S g:ℤ) := by
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hg]
      have := hdef g
      omega
    exact_mod_cast ht
  refine ⟨{ c:=c, boundary_zero:=h0, boundary_end:=hend, prefix_bound:=hcap, lower:=lo, upper:=up, lower_eq:=hlo, upper_eq:=hu,
            positive:=?_, band_difference:=hdiff, group_total:=htotal, parity:=?_,
            width_bound:=hbound, prefix_eq:=hprefix, change_card:=hchange,
            start_card:=hstart, start_bound:=hstartbound, suffix_card:=hsuffix,
            suffix_bound:=hsuffixbound }⟩
  · intro i
    have := hlpos i
    rw [← hlo] at this
    exact_mod_cast this
  · intro i
    rw [hdiff]
    omega

/-- Full numerical reduction with positive final natural widths, exact original
group totals, unchanged parity, and the explicit sparse correction bounds. -/
theorem exists_comparable_corrected_allocation {m : ℕ} (hm : 2≤m)
    (R : ℝ) (hR : 1≤R) (S : Fin m → ℕ) (a : Fin m)
    (hlo : ∀ g,(S a:ℝ)/R≤S g) (hhi : ∀ g,S g≤S a)
    (hlarge : comparableSizeBound m R<S a) :
    ∃ q : ℕ, m≤q ∧ q≤comparableQuotientBound m R ∧
    ∃ name : Fin q → Fin m, Function.Surjective name ∧
    ∃ p : Fin q → ℕ, (∀ i,p i≤1) ∧
      (∀ g,(∑ i,if name i=g then p i else 0)=S g%2) ∧
    let H := ∑ g,S g/2
    let d : Fin m → ℤ := fun g => (S g/2:ℕ) -
      (∑ i,if name i=g then (PieceBaseline.lower H i:ℤ) else 0)
    (∑ g,d g)=0 ∧
    100*((q:ℝ)+1)^2+200*((m:ℝ)+1)^2*(∑ g,|(d g:ℝ)|)≤(H/q:ℕ) ∧
    Nonempty (CorrectedComparableBaseline name H p S d) := by
  obtain ⟨q,hmq,hqQ,name,hcovers,p,hp,hpar,htotal,hdef,hd,hw⟩ :=
    exists_comparable_baseline_allocation hm R hR S a hlo hhi hlarge
  exact ⟨q,hmq,hqQ,name,hcovers,p,hp,hpar,hd,hw,
    exists_corrected_comparable_baseline (by omega) name hcovers _ p S _ hdef hd hw⟩

namespace CorrectedComparableBaseline

variable {m q : ℕ} {name : Fin q → Fin m} {H : ℕ} {p : Fin q → ℕ}
  {S : Fin m → ℕ} {d : Fin m → ℤ}

/-- Both final bands are inhabited, hence each actual path piece has at least two vertices. -/
theorem bands_positive (r : CorrectedComparableBaseline name H p S d) (i : Fin q) :
    0<r.lower i ∧ 0<r.upper i := by
  have := r.positive i
  rw [r.band_difference]
  omega

theorem size_ge_two (r : CorrectedComparableBaseline name H p S d) (i : Fin q) :
    2≤r.lower i+r.upper i := by
  have := r.bands_positive i
  omega

theorem lower_margin (r : CorrectedComparableBaseline name H p S d) (i : Fin q) :
    ((H/q:ℕ):ℤ)-2*(∑ g,|d g|)≤(r.lower i:ℤ) := by
  have hl : ((H/q:ℕ):ℤ)≤(PieceBaseline.lower H i:ℤ) := by
    exact_mod_cast (show H/q≤PieceBaseline.lower H i by simp [PieceBaseline.lower])
  rw [r.lower_eq]
  have := (abs_le.mp (r.width_bound i.val)).1
  omega

/-- These are bounds on the literal physical block-prefix correction list. -/
theorem physical_prefix_bound (r : CorrectedComparableBaseline name H p S d)
    (j : ℕ) (hj : j≤2*q) :
    |((physicalChanges r.c q).take j).sum|≤∑ g,|d g| := by
  rw [physical_prefix_eq r.c q j r.boundary_zero r.boundary_end hj]
  exact r.start_bound j

/-- Each vacancy changes by twice the literal suffix sum of the width corrections. -/
theorem literal_suffix_bound (r : CorrectedComparableBaseline name H p S d)
    (k : ℕ) (hk : k≤q) :
    |2*((depthChanges r.c q).drop k).sum|≤2*(∑ g,|d g|) := by
  rw [literal_suffix_eq r.c q k hk]
  exact r.suffix_bound k

end CorrectedComparableBaseline

end ExactPath
