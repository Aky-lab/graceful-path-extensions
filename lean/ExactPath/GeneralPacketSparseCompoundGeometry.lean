import ExactPath.ComparablePacketDrift
import ExactPath.GeneralPacketCompoundWitness

namespace ExactPath.QuotientPacket
open ComparablePacketGeometry SparseSizeCorrection
variable {I : Type*} {Q : SimpleGraph I} {h : ℕ} (g : GracefulLabeling Q h)

theorem sparse_compound_baseline_trial_bound (a b : Fin (h+1) → ℕ) (W D i j : ℕ)
    (ha : ∀ v,W≤a v ∧ a v≤W+D) (hb : ∀ v,W≤b v ∧ b v≤W+D)
    (hi : i<2*(h+1)) (hj : j<2*(h+1)) (e : Q.edgeSet)
    (hd : Nat.dist i j=2*((g.colors e).val+1)) (t : ℤ) :
    |trial t ((NestedPacket.physicalWidths a b).take i).sum
      ((NestedPacket.physicalWidths a b).take j).sum
      (vacancy (a:=a) (b:=b) g e) (decide (i≤j))-t|≤2*(h+1)*D := by
  by_cases hij : i≤j
  · simp only [hij,decide_true]
    have hbnd := vacancy_prefix_drift g a b W D i j ha hb e hij hj.le
      (by unfold Nat.dist at hd; omega)
    have hh := trial_drift_forward t
      ((NestedPacket.physicalWidths a b).take i).sum
      ((NestedPacket.physicalWidths a b).take j).sum
      (vacancy (a:=a) (b:=b) g e) (2*(h+1)*D)
      (prefix_sum_mono _ hij) hbnd
    convert hh using 1 <;> push_cast <;> ring
  · simp only [hij,decide_false]
    have hbnd := vacancy_prefix_drift g a b W D j i ha hb e (by omega) hi.le
      (by unfold Nat.dist at hd; omega)
    have hh := trial_drift_backward t
      ((NestedPacket.physicalWidths a b).take i).sum
      ((NestedPacket.physicalWidths a b).take j).sum
      (vacancy (a:=a) (b:=b) g e) (2*(h+1)*D)
      (prefix_sum_mono _ (by omega)) hbnd
    convert hh using 1 <;> push_cast <;> ring

/-- Exact corrected bridge bound. Each exceptional start/vacancy is charged
only where that actual block or vacant length is used. -/
theorem sparse_compound_corrected_trial_bound (a b a' b' : Fin (h+1) → ℕ)
    (c : ℕ → ℤ) (h0 : c 0=0) (hend : c (h+1)=0)
    (hca : ∀ v,(a' v:ℤ)=a v+widthChange c v.val)
    (hcb : ∀ v,(b' v:ℤ)=b v+widthChange c v.val)
    (W D i j : ℕ)
    (ha : ∀ v,W≤a v ∧ a v≤W+D) (hb : ∀ v,W≤b v ∧ b v≤W+D)
    (hi : i<2*(h+1)) (hj : j<2*(h+1)) (e : Q.edgeSet)
    (hd : Nat.dist i j=2*((g.colors e).val+1)) (t : ℤ) :
    |trial t ((NestedPacket.physicalWidths a' b').take i).sum
      ((NestedPacket.physicalWidths a' b').take j).sum
      (vacancy (a:=a') (b:=b') g e) (decide (i≤j))-t|≤
      2*(h+1)*D+|blockStartChange c (h+1) i|+|blockStartChange c (h+1) j|+
        |suffixChange c (h+1) ((vacancyCut g e).val+1)| := by
  have hE := physical_prefix_change_eq a b a' b' c hca hcb h0 hend i hi.le
  have hF := physical_prefix_change_eq a b a' b' c hca hcb h0 hend j hj.le
  have hP := innerOrder_change a b a' b' c hca hcb (vacancyCut g e).castSucc
  have hh := trial_perturbation t _ _ _ _ _ _ (2*(h+1)*D) (decide (i≤j))
    _ _ _ hE hF hP (sparse_compound_baseline_trial_bound g a b W D i j ha hb hi hj e hd t)
  convert hh using 1 <;> push_cast <;> ring

end ExactPath.QuotientPacket
