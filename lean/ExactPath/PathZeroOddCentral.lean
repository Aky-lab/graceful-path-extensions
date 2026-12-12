import ExactPath.PathZeroEven

/-! # The central zero on odd paths of order 1 modulo 4

Two odd endpoint orders supply disjoint low and high tails around the
central zero. Their missing four sums are filled explicitly. The isolated
width-three case has a finite, kernel-checked witness. Width one (P5) is
excluded, exactly as required by the source theorem.
-/
namespace ExactPath.PathZero

private def swappedAppend (n k : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i<n then k+f i else g (i-n)

private theorem swappedAppend_perm {n k : ℕ} {f g : ℕ → ℕ}
    (hf : RangePerm n f) (hg : RangePerm k g) :
    RangePerm (n+k) (swappedAppend n k f g) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    simp only [swappedAppend]
    split_ifs with h
    · have := hf.maps_lt i h; omega
    · exact lt_of_lt_of_le (hg.maps_lt (i-n) (by omega)) (by omega)
  · intro i hi j hj hij
    simp only [swappedAppend] at hij
    split_ifs at hij with h1 h2
    · exact hf.injective i h1 j h2 (by omega)
    · have := hg.maps_lt (j-n) (by omega); omega
    · have := hg.maps_lt (i-n) (by omega); omega
    · have := hg.injective (i-n) (by omega) (j-n) (by omega) hij; omega
  · intro x hx
    by_cases h : x<k
    · obtain ⟨i,hi,hix⟩ := hg.surjective x h
      refine ⟨n+i,by omega,?_⟩
      simp [swappedAppend,show ¬n+i<n by omega,hix]
    · obtain ⟨i,hi,hix⟩ := hf.surjective (x-k) (by omega)
      refine ⟨i,by omega,?_⟩
      simp only [swappedAppend,hi,if_true,hix]; omega

private theorem perm_of_fin (n : ℕ) (f : ℕ → ℕ)
    (hm : ∀ i : Fin n, f i.val<n)
    (hi : ∀ i j : Fin n, f i.val=f j.val → i=j)
    (hs : ∀ x : Fin n, ∃ i : Fin n, f i.val=x.val) : RangePerm n f := by
  refine ⟨fun i h => hm ⟨i,h⟩,?_,?_⟩
  · intro i hi' j hj' h
    exact congrArg Fin.val (hi ⟨i,hi'⟩ ⟨j,hj'⟩ h)
  · intro x hx
    obtain ⟨i,hi⟩ := hs ⟨x,hx⟩
    exact ⟨i.val,i.isLt,hi⟩

private def smallSeed (i : ℕ) : ℕ :=
  (![1,2,4,3,2,0,0,1,3,5,6,4,5] : Fin 13 → ℕ) ⟨i%13,by omega⟩

private theorem smallSeed_alpha : IsAlphaPathOrder 7 6 smallSeed := by
  refine ⟨Or.inr rfl,?_,?_,?_⟩
  · exact perm_of_fin _ _ (by decide) (by decide) (by decide)
  · exact perm_of_fin _ _ (by decide) (by decide) (by decide)
  · exact perm_of_fin _ _ (by decide) (by decide) (by decide)

private def centralOrder (r : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i<2*r-1 then (if i%2=0 then 1 else 2)+f i
  else if i=2*r-1 then 0
  else if i=2*r then 0
  else if i=2*r+1 then 1
  else r+1+g (i-(2*r+2))

set_option maxHeartbeats 2000000 in
private theorem centralOrder_alpha (r : ℕ) (hr : 2≤r)
    {f g : ℕ → ℕ} (hf : IsAlphaPathOrder r (r-1) f)
    (hg : IsAlphaPathOrder r (r-1) g)
    (hfl : f (2*r-2)=1) (hg0 : g 0=r-1) :
    IsAlphaPathOrder (2*r+1) (2*r) (centralOrder r f g) := by
  have hone : RangePerm 1 (fun _ => 0) := by
    exact perm_of_fin _ _ (by decide) (by decide) (by decide)
  have hthree : RangePerm 3 (fun i => if i=0 then 2 else if i=1 then 0 else 1) := by
    exact perm_of_fin _ _ (by decide) (by decide) (by decide)
  refine ⟨Or.inr rfl,?_,?_,?_⟩
  · have h := (swappedAppend_perm hf.low hone).append_perm hg.low
    rw [show r+1+r=2*r+1 by omega] at h
    apply h.congr
    intro i hi
    have harg : 2*i-(2*r+2)=2*(i-(r+1)) := by omega
    simp only [RangePerm.append,swappedAppend,centralOrder,harg]
    split_ifs <;> omega
  · have h := (swappedAppend_perm hf.high (RangePerm.id 2)).append_perm hg.high
    rw [show (r-1+2)+(r-1)=2*r by omega] at h
    apply h.congr
    intro i hi
    simp only [RangePerm.append,swappedAppend,centralOrder]
    split_ifs <;> (try omega)
    all_goals
      have harg : 2*i+1-(2*r+2)=2*(i-(r-1+2))+1 := by omega
      rw [harg]
      omega
  · have h := ((swappedAppend_perm hf.sums hthree).append_perm hone).append_perm hg.sums
    rw [show (r+(r-1)-1+3+1)+(r+(r-1)-1)=(2*r+1)+2*r-1 by omega] at h
    apply h.congr
    intro i hi
    have hn : r+(r-1)-1=2*r-2 := by omega
    by_cases hlt : i<2*r-2
    · simp (disch := omega) only [RangePerm.append,swappedAppend,centralOrder,
        if_pos,if_neg,if_true,if_false]
      split_ifs <;> omega
    · by_cases he0 : i=2*r-2
      · subst i
        simp (disch := omega) only [RangePerm.append,swappedAppend,centralOrder,
          if_pos,if_neg,if_true,if_false,hfl]
        all_goals omega
      · by_cases he1 : i=2*r-1
        · subst i
          simp (disch := omega) only [RangePerm.append,swappedAppend,centralOrder,
            if_pos,if_neg,if_true,if_false]
        · by_cases he2 : i=2*r
          · subst i
            simp (disch := omega) only [RangePerm.append,swappedAppend,centralOrder,
              if_pos,if_neg,if_true,if_false]
          · by_cases he3 : i=2*r+1
            · subst i
              simp (disch := omega) only [RangePerm.append,swappedAppend,centralOrder,
                if_pos,if_neg,if_true,if_false,show 2*r+1+1-(2*r+2)=0 by omega,hg0]
              omega
            · have h0 : i-(r+(r-1)-1+3+1)=i-(2*r+2) := by omega
              have h1 : i+1-(2*r+2)=i-(2*r+2)+1 := by omega
              simp (disch := omega) only [RangePerm.append,swappedAppend,centralOrder,
                if_pos,if_neg,if_true,if_false,h0,h1]
              omega

/-- A central majority-class mark has index zero except at width one.
The singleton width zero is not needed by the small-leaf application. -/
theorem odd_central_order (r : ℕ) (hr : 2≤r) :
    ∃ f, IsAlphaPathOrder (2*r+1) (2*r) f ∧ f (2*r)=0 := by
  by_cases h3 : r=3
  · subst r
    exact ⟨smallSeed,smallSeed_alpha,by decide⟩
  · obtain ⟨f,hf,_,hfl⟩ := exists_odd_alpha_path_order (r-1) (r-2) (by omega)
      (Or.inr (by omega))
    obtain ⟨g,hg,hg0,_⟩ := exists_odd_alpha_path_order (r-1) (r-1) le_rfl
      (Or.inr (by omega))
    rw [show r-1+1=r by omega] at hf hg
    have hfl' : f (2*r-2)=1 := by
      rw [show 2*r-2=2*(r-1) by omega,hfl]; omega
    refine ⟨centralOrder r f g,centralOrder_alpha r hr hf hg hfl' hg0,?_⟩
    simp [centralOrder,show ¬2*r<2*r-1 by omega,show 2*r≠2*r-1 by omega]

/-- Actual alpha labeling of the path of order `4*r+1` with central rank zero. -/
theorem odd_central (r : ℕ) (hr : 2≤r) :
    ∃ f : AlphaLabeling (SimpleGraph.pathGraph (4*r+1)) (4*r),
      f.cut=2*r+1 ∧ (f.label ⟨2*r,by omega⟩).val=0 := by
  obtain ⟨f,hf,h0⟩ := odd_central_order r hr
  have hn : 0<(2*r+1)+2*r := by omega
  have main : ∀ hj : 2*r<(2*r+1)+2*r,
      ∃ F : AlphaLabeling (SimpleGraph.pathGraph ((2*r+1)+2*r)) ((2*r+1)+2*r-1),
        F.cut=2*r+1 ∧ (F.label ⟨2*r,hj⟩).val=0 := by
    intro hj
    refine ⟨(hf.toAlphaIndexing hn).toAlphaLabeling,rfl,?_⟩
    rw [IsAlphaPathOrder.toAlphaLabeling_value]
    simp [h0]
  rw [show (2*r+1)+2*r=4*r+1 by omega,show 4*r+1-1=4*r by omega] at main
  exact main (by omega)

end ExactPath.PathZero
