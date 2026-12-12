import ExactPath.IntervalExperimentKernelRectangles

namespace ExactPath.IntervalExperiment.Kernel

theorem WitnessTree.checkAll_node {C : Nat → KeyTree} {n key : Nat}
    {l r : WitnessTree} {w : JoinWitness}
    (hl : l.checkAll C n=true) (hw : witnessCheck C n key w=true)
    (hr : r.checkAll C n=true) : (WitnessTree.node l key w r).checkAll C n=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hw⟩,hr⟩

theorem KeyTree.check_node {l r : KeyTree} {key lo hi : Nat}
    (hk : decide (lo≤key ∧ key<hi)=true)
    (hl : l.check lo key=true) (hr : r.check (key+1) hi=true) :
    (KeyTree.node l key r).check lo hi=true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hk,hl⟩,hr⟩

theorem KeyTree.size_node {l r : KeyTree} {key a b : Nat}
    (hl : l.size=a) (hr : r.size=b) : (KeyTree.node l key r).size=a+b+1 := by
  simp only [size,hl,hr]

end ExactPath.IntervalExperiment.Kernel
