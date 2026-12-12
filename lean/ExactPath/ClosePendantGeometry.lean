import ExactPath.ClosePendantWidths
import ExactPath.ClosePendantEndpoint

namespace ExactPath.ClosePendant
open Discrepancy NestedPacket
open scoped BigOperators

@[simp] theorem natPrefix_extend {h : ℕ} (a : Fin h → ℕ) (c j : ℕ) :
    natPrefix (Fin.cases c a) (j+1)=c+natPrefix a j := by
  simp [natPrefix,List.ofFn_succ]

theorem blockPrefix_extend {h : ℕ} (a : Fin h → ℕ) (c : ℕ) (i : Fin h) :
    blockPrefix (Fin.cases c a) i.succ=c+natPrefix a i.val := by
  rw [← take_sum_eq_blockPrefix]
  exact natPrefix_extend a c i.val

theorem natPrefix_succ {h : ℕ} (a : Fin h → ℕ) (i : Fin h) :
    natPrefix a (i.val+1)=natPrefix a i.val+a i := by
  rw [natPrefix,List.sum_take_succ _ _ (by simpa using i.isLt)]
  simp [natPrefix]

theorem innerOrder_extend {h : ℕ} (a : Fin h → ℕ) (c : ℕ) (i : Fin h) :
    innerOrder (Fin.cases c a) i.castSucc=natPrefix a h-natPrefix a i.val := by
  rw [← drop_sum_eq_innerOrder]
  simp only [List.ofFn_succ,Fin.val_castSucc,List.drop_succ_cons]
  have hh := List.sum_take_add_sum_drop (List.ofFn a) i.val
  rw [List.sum_ofFn] at hh
  rw [prefix_total]
  change (List.drop i.val (List.ofFn a)).sum=∑ j,a j-(List.take i.val (List.ofFn a)).sum
  omega

/-- Inward coordinate of an actual indexed vertex. -/
def inwardIndex {a b : ℕ} (x : Fin a ⊕ Fin b) : ℕ := indexedClassSize x-1-classIndex x

theorem index_inward {a b : ℕ} (x : Fin a ⊕ Fin b) :
    classIndex x+inwardIndex x+1=indexedClassSize x := by
  cases x with
  | inl x => have := x.isLt; simp only [inwardIndex,indexedClassSize,classIndex,Sum.elim_inl]; omega
  | inr x => have := x.isLt; simp only [inwardIndex,indexedClassSize,classIndex,Sum.elim_inr]; omega

/-- Boundary after removal of the core's own outer band. -/
def inwardBoundary {h : ℕ} (a b : Fin h → ℕ) (i : Fin h) (side : Bool) : ℕ :=
  if i.val%2=0 then
    natPrefix (fun j => a j+b j) h-natPrefix (if side then b else a) i.val
  else natPrefix (if side then a else b) (i.val+1)

/-- Exact four-case bridge geometry, valid for an arbitrarily large core. -/
theorem inward_port_distance {h : ℕ} {V : Fin (h+1) → Type*}
    {G : ∀ i,SimpleGraph (V i)} (a b : Fin h → ℕ) (a₀ b₀ : ℕ)
    (F : ∀ i,AlphaIndexing (G i) (Fin.cases a₀ a i) (Fin.cases b₀ b i))
    (r : V 0) (i : Fin h) (w : V i.succ) (v d : ℕ)
    (hs : ((F i.succ).vertex w).isLeft=tipLow (i.val+1) ((F 0).vertex r).isLeft)
    (hv : v < indexedClassSize ((F i.succ).vertex w))
    (hi : classIndex ((F i.succ).vertex w)=
      if i.val%2=0 then v else indexedClassSize ((F i.succ).vertex w)-1-v)
    (he : v+d=inwardIndex ((F 0).vertex r)+
      inwardBoundary a b i ((F 0).vertex r).isLeft) :
    Nat.dist (vertexRank F ⟨0,r⟩).val (vertexRank F ⟨i.succ,w⟩).val=d := by
  have ht : (∑ j,Fin.cases a₀ a j)+(∑ j,Fin.cases b₀ b j)=
      a₀+b₀+natPrefix (fun j => a j+b j) h := by
    simp only [Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,prefix_total,Finset.sum_add_distrib]
    omega
  have hpa : natPrefix a i.val≤natPrefix a h := by simpa only [prefix_total] using prefix_le_total a i.val
  have hpb : natPrefix b i.val≤natPrefix b h := by simpa only [prefix_total] using prefix_le_total b i.val
  have hpa1 : natPrefix a (i.val+1)≤natPrefix a h := by simpa only [prefix_total] using prefix_le_total a (i.val+1)
  have hpb1 : natPrefix b (i.val+1)≤natPrefix b h := by simpa only [prefix_total] using prefix_le_total b (i.val+1)
  have hK : natPrefix (fun j => a j+b j) h=natPrefix a h+natPrefix b h := prefix_add _ _ _
  have hna := natPrefix_succ a i
  have hnb := natPrefix_succ b i
  have hroot := index_inward ((F 0).vertex r)
  change Nat.dist (rank (Fin.cases a₀ a) (Fin.cases b₀ b) ⟨0,(F 0).vertex r⟩).val
    (rank (Fin.cases a₀ a) (Fin.cases b₀ b) ⟨i.succ,(F i.succ).vertex w⟩).val=d
  cases hr : (F 0).vertex r with
  | inl x =>
    cases hw : (F i.succ).vertex w with
    | inl y =>
      have hp : i.val%2≠0 := by
        by_contra hp
        have hp' : (i.val+1)%2≠0 := by omega
        rw [hr,hw] at hs
        simp [tipLow,hp'] at hs
      rw [hr] at he hroot
      rw [hw] at hi hv
      simp only [indexedClassSize,classIndex,Sum.elim_inl,Fin.cases_succ,
        Fin.cases_zero,if_neg hp,inwardBoundary,Sum.isLeft_inl,if_true] at he hi hv hroot
      rw [rank_low,rank_low,blockPrefix_zero,blockPrefix_extend]
      simp only [zero_add,Nat.dist]
      omega
    | inr y =>
      have hp : i.val%2=0 := by
        by_contra hp
        have hp' : (i.val+1)%2=0 := by omega
        rw [hr,hw] at hs
        simp [tipLow,hp'] at hs
      rw [hr] at he hroot
      rw [hw] at hi hv
      simp only [indexedClassSize,classIndex,Sum.elim_inl,Sum.elim_inr,
        Fin.cases_succ,Fin.cases_zero,if_pos hp,inwardBoundary,Sum.isLeft_inl,if_true] at he hi hv hroot
      rw [rank_low,rank_high,blockPrefix_zero,blockPrefix_extend,ht]
      simp only [zero_add,Nat.dist]
      omega
  | inr x =>
    cases hw : (F i.succ).vertex w with
    | inl y =>
      have hp : i.val%2=0 := by
        by_contra hp
        have hp' : (i.val+1)%2=0 := by omega
        rw [hr,hw] at hs
        simp [tipLow,hp'] at hs
      rw [hr] at he hroot
      rw [hw] at hi hv
      simp only [indexedClassSize,classIndex,Sum.elim_inl,Sum.elim_inr,
        Fin.cases_succ,Fin.cases_zero,if_pos hp,inwardBoundary,Sum.isLeft_inr,Bool.false_eq_true,if_false] at he hi hv hroot
      rw [rank_high,rank_low,blockPrefix_zero,blockPrefix_extend,ht]
      simp only [zero_add,Nat.dist]
      omega
    | inr y =>
      have hp : i.val%2≠0 := by
        by_contra hp
        have hp' : (i.val+1)%2≠0 := by omega
        rw [hr,hw] at hs
        simp [tipLow,hp'] at hs
      rw [hr] at he hroot
      rw [hw] at hi hv
      simp only [indexedClassSize,classIndex,Sum.elim_inr,Fin.cases_succ,
        Fin.cases_zero,if_neg hp,inwardBoundary,Sum.isLeft_inr,Bool.false_eq_true,if_false] at he hi hv hroot
      rw [rank_high,rank_high,blockPrefix_zero,blockPrefix_extend,ht]
      simp only [zero_add,Nat.dist]
      have hx := x.isLt
      have hy := y.isLt
      simp only [Fin.cases_zero,Fin.cases_succ] at hx hy
      omega

/-- The exact natural endpoint coordinate is constructed, not assumed. -/
theorem exists_inward_margin (E e T d bound : ℕ)
    (he : E≤e) (hroom : e+E<bound) (hT : T≤d+E) (hd : d≤T+E) :
    ∃ v : ℕ,v<bound ∧ v+d=e+T := by
  refine ⟨e+T-d,by omega,by omega⟩
end ExactPath.ClosePendant
