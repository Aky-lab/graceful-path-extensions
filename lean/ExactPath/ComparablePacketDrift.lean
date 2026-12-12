import ExactPath.ComparablePacketGeometry
import ExactPath.QuotientPacketRootedPorts

namespace ExactPath.ComparablePacketGeometry
open ExactPath.QuotientPacket
open SparseSizeCorrection

/-- Literal bridge recurrence is stable under its three signed changes. -/
theorem trial_perturbation (t : ℤ) (E F P E' F' P' K : ℕ) (forward : Bool)
    (dE dF dP : ℤ) (hE : (E':ℤ)=E+dE) (hF : (F':ℤ)=F+dF)
    (hP : (P':ℤ)=P+dP) (hbase : |trial t E F P forward-t|≤K) :
    |trial t E' F' P' forward-t|≤(K:ℤ)+|dE|+|dF|+|dP| := by
  have hElo := neg_abs_le dE
  have hEhi := le_abs_self dE
  have hFlo := neg_abs_le dF
  have hFhi := le_abs_self dF
  have hPlo := neg_abs_le dP
  have hPhi := le_abs_self dP
  rw [abs_le] at hbase ⊢
  cases forward <;> simp only [trial,Bool.false_eq_true,if_false,if_true] at *
  all_goals constructor <;> omega

theorem width_perturbation (a b a' b' W : ℕ) (da db : ℤ)
    (ha : (a':ℤ)=a+da) (hb : (b':ℤ)=b+db)
    (hWa : W≤a ∧ a≤W+2) (hWb : W≤b ∧ b≤W+2) :
    |(a':ℤ)-b'|≤2+|da|+|db| := by
  have hlo := neg_abs_le da
  have hhi := le_abs_self da
  have hlo' := neg_abs_le db
  have hhi' := le_abs_self db
  rw [abs_le]
  constructor <;> omega

variable {I : Type*} {Q : SimpleGraph I} {h : ℕ} (g : GracefulLabeling Q h)

/-- Baseline bridge drift from the actual physical prefix and vacancy sums. -/
theorem baseline_trial_bound (a b : Fin (h+1) → ℕ) (W i j : ℕ)
    (ha : ∀ v,W≤a v ∧ a v≤W+2) (hb : ∀ v,W≤b v ∧ b v≤W+2)
    (hi : i<2*(h+1)) (hj : j<2*(h+1)) (e : Q.edgeSet)
    (hd : Nat.dist i j=2*((g.colors e).val+1)) (t : ℤ) :
    |trial t ((NestedPacket.physicalWidths a b).take i).sum
      ((NestedPacket.physicalWidths a b).take j).sum
      (vacancy (a:=a) (b:=b) g e) (decide (i≤j))-t|≤4*(h+1) := by
  by_cases hij : i≤j
  · simp only [hij,decide_true]
    have hbnd := vacancy_prefix_drift g a b W 2 i j ha hb e hij hj.le
      (by unfold Nat.dist at hd; omega)
    have hh := trial_drift_forward t
      ((NestedPacket.physicalWidths a b).take i).sum
      ((NestedPacket.physicalWidths a b).take j).sum
      (vacancy (a:=a) (b:=b) g e) (2*(h+1)*2)
      (prefix_sum_mono _ hij) hbnd
    convert hh using 1 <;> push_cast <;> ring
  · simp only [hij,decide_false]
    have hbnd := vacancy_prefix_drift g a b W 2 j i ha hb e (by omega) hi.le
      (by unfold Nat.dist at hd; omega)
    have hh := trial_drift_backward t
      ((NestedPacket.physicalWidths a b).take i).sum
      ((NestedPacket.physicalWidths a b).take j).sum
      (vacancy (a:=a) (b:=b) g e) (2*(h+1)*2)
      (prefix_sum_mono _ (by omega)) hbnd
    convert hh using 1 <;> push_cast <;> ring

/-- Exact corrected bridge bound. Each exceptional start/vacancy is charged
only where that actual block or vacant length is used. -/
theorem corrected_trial_bound (a b a' b' : Fin (h+1) → ℕ)
    (c : ℕ → ℤ) (h0 : c 0=0) (hend : c (h+1)=0)
    (hca : ∀ v,(a' v:ℤ)=a v+widthChange c v.val)
    (hcb : ∀ v,(b' v:ℤ)=b v+widthChange c v.val)
    (W i j : ℕ)
    (ha : ∀ v,W≤a v ∧ a v≤W+2) (hb : ∀ v,W≤b v ∧ b v≤W+2)
    (hi : i<2*(h+1)) (hj : j<2*(h+1)) (e : Q.edgeSet)
    (hd : Nat.dist i j=2*((g.colors e).val+1)) (t : ℤ) :
    |trial t ((NestedPacket.physicalWidths a' b').take i).sum
      ((NestedPacket.physicalWidths a' b').take j).sum
      (vacancy (a:=a') (b:=b') g e) (decide (i≤j))-t|≤
      4*(h+1)+|blockStartChange c (h+1) i|+|blockStartChange c (h+1) j|+
        |suffixChange c (h+1) ((vacancyCut g e).val+1)| := by
  have hE := physical_prefix_change_eq a b a' b' c hca hcb h0 hend i hi.le
  have hF := physical_prefix_change_eq a b a' b' c hca hcb h0 hend j hj.le
  have hP := innerOrder_change a b a' b' c hca hcb (vacancyCut g e).castSucc
  have hh := trial_perturbation t _ _ _ _ _ _ (4*(h+1)) (decide (i≤j))
    _ _ _ hE hF hP (baseline_trial_bound g a b W i j ha hb hi hj e hd t)
  convert hh using 1 <;> push_cast <;> ring

end ExactPath.ComparablePacketGeometry
