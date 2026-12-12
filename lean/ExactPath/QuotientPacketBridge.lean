import ExactPath.QuotientPacketMargin
import ExactPath.PhysicalBlockPrefixes

namespace ExactPath.QuotientPacket

 theorem list_sum_bounds (l : List ℕ) (A D : ℕ)
    (hw : ∀ w ∈ l, A ≤ w ∧ w ≤ A+D) :
    l.length*A ≤ l.sum ∧ l.sum ≤ l.length*(A+D) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have ht : ∀ x ∈ l, A ≤ x ∧ x ≤ A+D := fun x hx => hw x (by simp [hx])
    have h := hw w (by simp)
    have hi := ih ht
    simp only [List.length_cons,List.sum_cons]
    constructor <;> nlinarith

 theorem prefix_interval_bounds (l : List ℕ) (A D i j : ℕ)
    (hw : ∀ w ∈ l, A ≤ w ∧ w ≤ A+D) (hij : i≤j) (hj : j≤l.length) :
    (j-i)*A ≤ (l.take j).sum-(l.take i).sum ∧
    (l.take j).sum-(l.take i).sum ≤ (j-i)*(A+D) := by
  have he : (l.take j).sum = (l.take i).sum + ((l.drop i).take (j-i)).sum := by
    rw [show j=i+(j-i) by omega,List.take_add,List.sum_append]
    simp
  have hb := list_sum_bounds ((l.drop i).take (j-i)) A D
    (fun w hw' => hw w (List.mem_of_mem_drop (List.mem_of_mem_take hw')))
  have hl : ((l.drop i).take (j-i)).length=j-i := by
    simp only [List.length_take,List.length_drop]
    omega
  rw [hl] at hb
  rw [he,Nat.add_sub_cancel_left]
  exact hb

/-- Any two sums of the same number of widths in `[A,A+D]` differ by at
most that number times `D`; no equal packet-size premise is used. -/
 theorem equal_count_sum_drift (l k : List ℕ) (A D : ℕ)
    (hl : ∀ w ∈ l, A ≤ w ∧ w ≤ A+D)
    (hk : ∀ w ∈ k, A ≤ w ∧ w ≤ A+D) (hcount : l.length=k.length) :
    |(l.sum : ℤ)-k.sum| ≤ l.length*D := by
  have h₁ := list_sum_bounds l A D hl
  have h₂ := list_sum_bounds k A D hk
  rw [← hcount] at h₂
  have hupper : l.length*(A+D)=l.length*A+l.length*D := Nat.mul_add _ _ _
  rw [hupper] at h₁ h₂
  rw [abs_le]
  constructor <;> omega

/-- Trial child coordinate solving the requested signed bridge equation. -/
def trial (t : ℤ) (parentStart childStart vacancy : ℕ) (forward : Bool) : ℤ :=
  t + parentStart-childStart + if forward then (vacancy : ℤ) else -(vacancy : ℤ)

 theorem trial_realizes (t : ℤ) (E F P : ℕ) (forward : Bool) :
    |((F : ℤ)+trial t E F P forward)-((E : ℤ)+t)| = P := by
  unfold trial
  cases forward <;> simp only [Bool.false_eq_true,if_false,if_true]
  · rw [show (F : ℤ)+(t+E-F+ -(P : ℤ))-(E+t)= -(P : ℤ) by ring]
    simp
  · rw [show (F : ℤ)+(t+E-F+(P : ℤ))-(E+t)= (P : ℤ) by ring]
    simp

 theorem trial_drift_forward (t : ℤ) (E F P C : ℕ) (hEF : E≤F)
    (hclose : |(P : ℤ)-(F-E : ℕ)| ≤ C) :
    |trial t E F P true-t| ≤ C := by
  unfold trial
  simp only [if_true]
  have he : ((F-E : ℕ) : ℤ) = (F : ℤ)-E := by omega
  rw [he] at hclose
  convert hclose using 1
  congr 1
  ring

 theorem trial_drift_backward (t : ℤ) (E F P C : ℕ) (hFE : F≤E)
    (hclose : |(P : ℤ)-(E-F : ℕ)| ≤ C) :
    |trial t E F P false-t| ≤ C := by
  unfold trial
  simp only [Bool.false_eq_true,if_false]
  have he : ((E-F : ℕ) : ℤ) = (E : ℤ)-F := by omega
  rw [he,abs_le] at hclose
  rw [abs_le]
  omega

/-- Literal physical band of a depth-indexed vertex. -/
def physicalBlock {n : ℕ} {a b : Fin n → ℕ} (i : Fin n)
    (x : Fin (a i) ⊕ Fin (b i)) : ℕ :=
  if x.isLeft then i.val else 2*n-1-i.val

 theorem rank_physical_prefix {n : ℕ} (a b : Fin n → ℕ) (i : Fin n)
    (x : Fin (a i) ⊕ Fin (b i)) :
    (NestedPacket.rank a b ⟨i,x⟩).val =
      ((NestedPacket.physicalWidths a b).take (physicalBlock i x)).sum + physicalIndex x := by
  cases x with
  | inl x =>
    simp only [physicalBlock,Sum.isLeft_inl,if_true,physicalIndex]
    rw [NestedPacket.physicalWidths_left_boundary,NestedPacket.rank_low]
  | inr x =>
    simp only [physicalBlock,Sum.isLeft_inr,Bool.false_eq_true,if_false,physicalIndex]
    rw [NestedPacket.physicalWidths_right_boundary,NestedPacket.rank_high_physical]

open scoped BigOperators

variable {I : Type*} {Q : SimpleGraph I} {h : ℕ} (g : GracefulLabeling Q h)
  (a b : Fin (h+1) → ℕ)

/-- The physical widths comprising a vacant inner suffix. -/
def vacancyWidths (e : Q.edgeSet) : List ℕ :=
  (List.ofFn a).drop ((vacancyCut g e).val+1) ++
    (List.ofFn b).drop ((vacancyCut g e).val+1)

 theorem vacancyWidths_length (e : Q.edgeSet) :
    (vacancyWidths g a b e).length=2*((g.colors e).val+1) := by
  have hc := vacancyCut_count g e
  have ht := (vacancyCut g e).isLt
  simp only [vacancyWidths,List.length_append,List.length_drop,List.length_ofFn]
  omega

 theorem vacancyWidths_sum (e : Q.edgeSet) :
    (vacancyWidths g a b e).sum=vacancy (a := a) (b := b) g e := by
  simp only [vacancyWidths,List.sum_append]
  rw [show (vacancyCut g e).val+1=(vacancyCut g e).castSucc.val+1 from rfl,
    NestedPacket.drop_sum_eq_innerOrder,NestedPacket.drop_sum_eq_innerOrder]
  simp [vacancy,NestedPacket.innerOrder,Finset.sum_add_distrib]

 theorem physicalWidths_bounds (A D : ℕ)
    (ha : ∀ i, A≤a i ∧ a i≤A+D) (hb : ∀ i, A≤b i ∧ b i≤A+D) :
    ∀ w ∈ NestedPacket.physicalWidths a b, A≤w ∧ w≤A+D := by
  intro w hw
  simp only [NestedPacket.physicalWidths,List.mem_append,List.mem_reverse,List.mem_ofFn] at hw
  rcases hw with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact ha i
  · exact hb i

 theorem vacancyWidths_bounds (A D : ℕ)
    (ha : ∀ i, A≤a i ∧ a i≤A+D) (hb : ∀ i, A≤b i ∧ b i≤A+D)
    (e : Q.edgeSet) : ∀ w ∈ vacancyWidths g a b e, A≤w ∧ w≤A+D := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · have hh := List.mem_of_mem_drop hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact ha i
  · have hh := List.mem_of_mem_drop hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact hb i

/-- Actual cumulative vacancy and actual physical block starts differ by at
most `2dD` whenever their block indices are `2d` apart. -/
 theorem vacancy_prefix_drift (A D i j : ℕ)
    (ha : ∀ k, A≤a k ∧ a k≤A+D) (hb : ∀ k, A≤b k ∧ b k≤A+D)
    (e : Q.edgeSet) (hij : i≤j) (hj : j≤2*(h+1))
    (hd : j-i=2*((g.colors e).val+1)) :
    |(vacancy (a := a) (b := b) g e : ℤ) -
      (((NestedPacket.physicalWidths a b).take j).sum-
       ((NestedPacket.physicalWidths a b).take i).sum : ℕ)| ≤ 2*(h+1)*D := by
  let l := NestedPacket.physicalWidths a b
  let segment := (l.drop i).take (j-i)
  have hl : l.length=2*(h+1) := by simp [l,NestedPacket.physicalWidths]; omega
  have hs : segment.length=j-i := by
    dsimp [segment]
    rw [List.length_take,List.length_drop,hl]
    omega
  have hw := physicalWidths_bounds a b A D ha hb
  have hm := equal_count_sum_drift (vacancyWidths g a b e) segment A D
    (vacancyWidths_bounds g a b A D ha hb e)
    (fun w hw' => hw w (List.mem_of_mem_drop (List.mem_of_mem_take hw')))
    (by rw [vacancyWidths_length,hs,hd])
  have he : (l.take j).sum=(l.take i).sum+segment.sum := by
    dsimp [segment]
    conv_lhs => rw [show j=i+(j-i) by omega,List.take_add,List.sum_append]
  rw [vacancyWidths_sum,vacancyWidths_length] at hm
  have hbound : (2*((g.colors e).val+1)*D : ℕ) ≤ 2*(h+1)*D := by
    have := (g.colors e).isLt
    nlinarith
  have hg : (l.take j).sum-(l.take i).sum=segment.sum := by omega
  change |(vacancy (a := a) (b := b) g e : ℤ)-((l.take j).sum-(l.take i).sum : ℕ)| ≤ _
  rw [hg]
  exact le_trans hm (by exact_mod_cast hbound)

end ExactPath.QuotientPacket
