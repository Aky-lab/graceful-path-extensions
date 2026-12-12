import ExactPath.TipGapFiniteInsertion

/-! The unrestricted positive construction in `two_slot_obstruction.tex`.
The parameter k counts the leaves after the first distinguished leaf. -/
namespace ExactPath.TipGap.Finite
open RegularGap
set_option maxHeartbeats 0

/-- Extend a permutation of an initial block by fixing the remaining ranks. -/
def patchRanks {m : ℕ} (f : Fin m → Fin m) (k : ℕ) (v : Fin (k+m)) : Fin (k+m) :=
  if h : v.val<m then ⟨(f ⟨v.val,h⟩).val,by have := (f ⟨v.val,h⟩).isLt; omega⟩ else v

theorem patchRanks_injective {m : ℕ} {f : Fin m → Fin m} (hf : Function.Injective f)
    (k : ℕ) : Function.Injective (patchRanks f k) := by
  intro x y h
  unfold patchRanks at h
  split_ifs at h with hx hy hy
  · have hh := congrArg Fin.val h
    exact Fin.ext (congrArg (fun i : Fin m => i.val) (hf (Fin.ext hh)))
  · have hh := congrArg Fin.val h
    change (f ⟨x.val,hx⟩).val = y.val at hh
    have := (f ⟨x.val,hx⟩).isLt
    omega
  · have hh := congrArg Fin.val h
    change x.val = (f ⟨y.val,hy⟩).val at hh
    have := (f ⟨y.val,hy⟩).isLt
    omega
  · exact h

noncomputable def patchEquiv {m : ℕ} (f : Fin m → Fin m) (hf : Function.Injective f)
    (k : ℕ) : Fin (k+m) ≃ Fin (k+m) := Equiv.ofBijective (patchRanks f k)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨patchRanks_injective hf k,rfl⟩)

def forkCoreParent : Fin 5 → Fin 6 := ![0,1,1,2,3]
def forkCoreRanks : Fin 7 → Fin 7 := ![0,6,2,4,3,1,5]
def forkCoreColors : Fin 6 → Fin 6 := ![5,3,1,0,2,4]
def forkCoreFinalLengths : Fin 6 → ℕ := ![8,6,3,1,4,7]

def forkCode (k : ℕ) : ParentCode (k+6) := fun i =>
  if h : i.val<5 then ⟨(forkCoreParent ⟨i.val,h⟩).val,by
    have := (forkCoreParent ⟨i.val,h⟩).isLt
    omega⟩ else 0

theorem forkCode_good (k : ℕ) : GoodParent (forkCode k) := by
  intro i
  unfold forkCode
  split_ifs with hi
  · have hh : ∀ i : Fin 5, (forkCoreParent i).val < i.val+1 := by decide +kernel
    exact hh ⟨i.val,hi⟩
  · simp

theorem forkCoreRanks_injective : Function.Injective forkCoreRanks := by decide +kernel
theorem forkCoreColors_injective : Function.Injective forkCoreColors := by decide +kernel
noncomputable def forkRanks (k : ℕ) : Fin (k+7) ≃ Fin (k+7) :=
  patchEquiv forkCoreRanks forkCoreRanks_injective k

theorem fork_old_length (k : ℕ) (i : Fin (k+6)) :
    Nat.dist ((forkRanks k (forkCode k i)).val) ((forkRanks k i.succ).val) =
      (patchRanks forkCoreColors k i).val+1 := by
  rcases i with ⟨i,hi⟩
  have hm1 : 1 % (k+7)=1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : 2 % (k+7)=2 := Nat.mod_eq_of_lt (by omega)
  have hm3 : 3 % (k+7)=3 := Nat.mod_eq_of_lt (by omega)
  have hm4 : 4 % (k+7)=4 := Nat.mod_eq_of_lt (by omega)
  have hm5 : 5 % (k+7)=5 := Nat.mod_eq_of_lt (by omega)
  have hm6 : 6 % (k+7)=6 := Nat.mod_eq_of_lt (by omega)
  by_cases h : i<6
  · interval_cases i <;>
      simp [forkRanks,patchEquiv,patchRanks,forkCode,forkCoreParent,forkCoreRanks,forkCoreColors,Nat.dist,hm1,hm2,hm3,hm4,hm5,hm6]
  · have h5 : ¬i<5 := by omega
    have h7 : ¬i+1<7 := by omega
    simp [forkRanks,patchEquiv,patchRanks,forkCode,h,h5,h7,forkCoreRanks,Nat.dist]

theorem fork_old_graceful (k : ℕ) : IsGracefulOrder (codeGraph (forkCode k)) (forkRanks k) := by
  apply (codeLengths_iff_graceful (forkCode_good k) (forkRanks k)).mp
  unfold codeLengths
  simp only [fork_old_length,List.nodup_ofFn]
  intro i j h
  exact patchRanks_injective forkCoreColors_injective k (Fin.ext (Nat.add_right_cancel h))

def forkFinalLengths (k : ℕ) (i : Fin (k+6)) : ℕ :=
  if h : i.val<6 then forkCoreFinalLengths ⟨i.val,h⟩ else i.val+3

theorem fork_final_length (k : ℕ) (i : Fin (k+6)) :
    Nat.dist (openTwo 6 4 (forkRanks k (forkCode k i))) (openTwo 6 4 (forkRanks k i.succ)) =
      forkFinalLengths k i := by
  rcases i with ⟨i,hi⟩
  have hm1 : 1 % (k+7)=1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : 2 % (k+7)=2 := Nat.mod_eq_of_lt (by omega)
  have hm3 : 3 % (k+7)=3 := Nat.mod_eq_of_lt (by omega)
  have hm4 : 4 % (k+7)=4 := Nat.mod_eq_of_lt (by omega)
  have hm5 : 5 % (k+7)=5 := Nat.mod_eq_of_lt (by omega)
  have hm6 : 6 % (k+7)=6 := Nat.mod_eq_of_lt (by omega)
  by_cases h : i<6
  · interval_cases i <;>
      simp [forkRanks,patchEquiv,patchRanks,forkCode,forkCoreParent,forkCoreRanks,
        forkFinalLengths,forkCoreFinalLengths,openTwo,openRank,Nat.dist,hm1,hm2,hm3,hm4,hm5,hm6]
  · have h5 : ¬i<5 := by omega
    have h7 : ¬i+1<7 := by omega
    have h4 : ¬i+1<4 := by omega
    have h6 : ¬i+1+1<6 := by omega
    simp [forkRanks,patchEquiv,patchRanks,forkCode,h,h5,h7,h4,h6,forkCoreRanks,
      forkFinalLengths,openTwo,openRank,Nat.dist] <;> omega

theorem fork_final_lengths_injective (k : ℕ) : Function.Injective (forkFinalLengths k) := by
  have hinj : Function.Injective forkCoreFinalLengths := by decide +kernel
  have hlt : ∀ i, forkCoreFinalLengths i<9 := by decide +kernel
  intro i j h
  unfold forkFinalLengths at h
  split_ifs at h with hi hj hj
  · exact Fin.ext (congrArg (fun i : Fin 6 => i.val) (hinj h))
  · have := hlt ⟨i.val,hi⟩
    omega
  · have := hlt ⟨j.val,hj⟩
    omega
  · exact Fin.ext (by omega)

theorem fork_final_lengths_avoid (k : ℕ) (i : Fin (k+6)) :
    forkFinalLengths k i≠5 ∧ forkFinalLengths k i≠2 := by
  unfold forkFinalLengths
  split_ifs with hi
  · have hh : ∀ i, forkCoreFinalLengths i≠5 ∧ forkCoreFinalLengths i≠2 := by decide +kernel
    exact hh ⟨i.val,hi⟩
  · constructor <;> omega

theorem fork_joint_inventory (k : ℕ) :
    (finalInventory (forkCode k) ⟨5,by omega⟩ (forkRanks k) (openTwo 6 4) 6 4).Nodup := by
  have hroot : (forkRanks k ⟨5,by omega⟩).val=1 := by
    simp [forkRanks,patchEquiv,patchRanks,forkCoreRanks]
  rw [finalInventory,hroot]
  have h6 : Nat.dist (openTwo 6 4 1) 6=5 := by decide +kernel
  have h2 : Nat.dist 6 4=2 := by decide +kernel
  rw [h6,h2]
  have hcode : codeLengths (forkCode k) (fun v => openTwo 6 4 (forkRanks k v)) =
      List.ofFn (forkFinalLengths k) := by
    simp only [codeLengths,fork_final_length]
  rw [hcode,List.nodup_append]
  refine ⟨List.nodup_ofFn.mpr (fork_final_lengths_injective k),by decide,?_⟩
  intro x hx y hy hxy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl
  · exact (fork_final_lengths_avoid k i).1 hxy
  · exact (fork_final_lengths_avoid k i).2 hxy


/-- For every positive leaf multiplicity t=k+1, the literal initial graceful
order extends with final x-rank 6 and y-rank 4. The old ranks are exactly
(0,6,2,4,3,1,5), followed by 7,8,... . -/
theorem fork_separated_family (k : ℕ) :
    (codeGraph (forkCode k)).IsTree ∧
    ∃ f : GracefulLabeling (codeGraph (forkCode k)) (k+6),
      f.label=forkRanks k ∧
      ∃ H : GracefulLabeling (codeGraph (finalCode (forkCode k) ⟨5,by omega⟩)) (k+8),
        ∀ v, (H.label v).val=jointNat f.label 6 4 v := by
  refine ⟨codeGraph_isTree (forkCode_good k),?_⟩
  obtain ⟨f,hf⟩ := fork_old_graceful k
  refine ⟨f,hf,?_⟩
  apply (joint_iff_graceful (forkCode_good k) ⟨5,by omega⟩ f.label
    ⟨6,by omega⟩ ⟨4,by omega⟩ (by intro h; have hh : (6 : ℕ)=4 := Fin.mk.inj h; omega)).mp
  rw [hf]
  exact fork_joint_inventory k

end ExactPath.TipGap.Finite
