import ExactPath.IntervalExperimentFastShiftKernel
import ExactPath.IntervalExperimentKernelSharding

namespace ExactPath.IntervalExperiment.Kernel

theorem FastWitnessTree.checkAll_node {C : Nat → KeyTree} {n code : Nat}
    {l r : FastWitnessTree} {w : CachedJoinWitness}
    (hl : l.checkAll C n=true) (hw : fastWitnessCheck C n code w=true)
    (hr : r.checkAll C n=true) : (FastWitnessTree.node l code w r).checkAll C n=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hw⟩,hr⟩

theorem MaskIndex.checkAll_node {C : Nat → KeyTree} {n key code : Nat} {l r : MaskIndex}
    (hl : l.checkAll C n=true)
    (hc : ((C n).contains code && (reflectionKey (n-1) (decodeOrder (n-1) code)==key))=true)
    (hr : r.checkAll C n=true) : (MaskIndex.node l key code r).checkAll C n=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hc⟩,hr⟩

/-- Sharding accounts for the pivot, not only its two subtrees. -/
theorem shiftRectangle_outer_node {M : Nat → KeyTree} {n size key : Nat} {l r inner : KeyTree}
    (hl : shiftRectangle M n size l inner=true)
    (hk : shiftRectangle M n size (.node .nil key .nil) inner=true)
    (hr : shiftRectangle M n size r inner=true) :
    shiftRectangle M n size (.node l key r) inner=true := by
  simp only [shiftRectangle,KeyTree.all,Bool.true_and,Bool.and_true] at *
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hk⟩,hr⟩

theorem shiftRectangle_inner_node {M : Nat → KeyTree} {n size key : Nat} {outer l r : KeyTree}
    (hl : shiftRectangle M n size outer l=true)
    (hk : shiftRectangle M n size outer (.node .nil key .nil)=true)
    (hr : shiftRectangle M n size outer r=true) :
    shiftRectangle M n size outer (.node l key r)=true := by
  simp only [shiftRectangle,KeyTree.all_iff_every,List.all_eq_true] at *
  have hall := KeyTree.every_and.mpr ⟨hl,KeyTree.every_and.mpr ⟨hk,hr⟩⟩
  apply KeyTree.every_imp hall
  intro a ha cut hc
  exact ⟨ha.1 cut hc,(ha.2.1 cut hc).2.1,ha.2.2 cut hc⟩

theorem shiftRectangle_inner_nil (M : Nat → KeyTree) (n size : Nat) (outer : KeyTree) :
    shiftRectangle M n size outer .nil=true := by
  simp only [shiftRectangle,KeyTree.all_iff_every,List.all_eq_true]
  induction outer with
  | nil => trivial
  | node l key r hl hr => exact ⟨hl,fun _ _=>trivial,hr⟩

theorem shiftClosure_of_rectangles {C M : Nat → KeyTree} {n : Nat}
    (h : ∀ size, 0<size → size<n → shiftRectangle M n size (C (n-size)) (C size)=true) :
    shiftClosureCheck C M n=true := by
  unfold shiftClosureCheck
  apply List.all_eq_true.mpr
  intro size hs
  have hslt : size<n := List.mem_range.mp (List.mem_of_mem_drop hs)
  have hspos : 0<size := by
    cases n with
    | zero => simp at hslt
    | succ k =>
      simp only [List.range_succ_eq_map,List.drop_succ_cons,List.drop_zero,List.mem_map] at hs
      obtain ⟨j,_,rfl⟩ := hs
      omega
  exact h size hspos hslt

end ExactPath.IntervalExperiment.Kernel
