import ExactPath.IntervalExperimentKernelBridge

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0

/-- A computation-only certificate family is sound at every checked order.
The theorem imports the mathematical adapter once; raw finite-check files need
only `IntervalExperimentKernel`. -/
theorem keysSound_of_checks (C : Nat → KeyTree) (W : Nat → WitnessTree) (K : Nat)
    (hK : K≤16) (hzero : C 0=.nil) (hone : C 1=.node .nil 0 .nil)
    (hfamily : ∀ n, 2≤n → n≤K → C n=(W n).forget)
    (hchecks : ∀ n, 2≤n → n≤K → (W n).checkAll C n=true) :
    ∀ n, n≤K → ExactPath.IntervalExperiment.KeysSound (fun j => (C j).toPublic) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hz : n=0
    · subst n
      intro key hk
      simp [hzero,KeyTree.toPublic,ExactPath.IntervalExperiment.KeyTree.keys] at hk
    by_cases ho : n=1
    · subst n
      intro key hk
      have hk0 : key=0 := by
        simpa [hone,KeyTree.toPublic,ExactPath.IntervalExperiment.KeyTree.keys] using hk
      subst key
      exact ⟨ExactPath.IntervalExperiment.Reachable.singleton,rfl⟩
    have hn2 : 2≤n := by omega
    have hp : ∀ k, k<n → ExactPath.IntervalExperiment.KeysSound (fun j => (C j).toPublic) k :=
      fun k hk => ih k hk (by omega)
    have hc : (W n).toPublic.checkAll (fun j => (C j).toPublic) n=true := by
      rw [WitnessTree.public_checkAll]
      exact hchecks n hn2 hn
    have hs := ExactPath.IntervalExperiment.WitnessTree.checkAll_sound (by omega : n≤16) hp hc
    intro key hk
    apply hs key
    simpa only [WitnessTree.public_forget, ← hfamily n hn2 hn] using hk

/-- The numerical endpoint counts precisely the literal recursive outputs:
all targets have derivations, every recursive choice is retained, and the
serialized keys are checked for uniqueness. -/
theorem reachable_card_of_kernel_checks (C : Nat → KeyTree) (W : Nat → WitnessTree)
    (K n lo hi : Nat) (hK : K≤16) (hn : n≤K)
    (hzero : C 0=.nil) (hone : C 1=.node .nil 0 .nil)
    (hfamily : ∀ j, 2≤j → j≤K → C j=(W j).forget)
    (hwitness : ∀ j, 2≤j → j≤K → (W j).checkAll C j=true)
    (hclosed : ∀ j, 2≤j → j≤K → closureCheck C j=true)
    (hordered : (C n).check lo hi=true) :
    Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable n es}
      =(C n).size := by
  let D : Nat → ExactPath.IntervalExperiment.KeyTree := fun j => (C j).toPublic
  have hs := keysSound_of_checks C W K hK hzero hone hfamily hwitness n hn
  have hb : 0∈(D 1).keys := by
    simp [D,hone,KeyTree.toPublic,ExactPath.IntervalExperiment.KeyTree.keys]
  have hc : ∀ j, 2≤j → j≤K → ExactPath.IntervalExperiment.closureCheck D j=true := by
    intro j hj hbound
    rw [← closureCheck_eq]
    exact hclosed j hj hbound
  have hcomplete := ExactPath.IntervalExperiment.complete_from_closure D K hK hb hc n hn
  have hsort : (D n).check lo hi=true := by
    change (C n).toPublic.check lo hi=true
    rw [KeyTree.public_check]
    exact hordered
  have result := ExactPath.IntervalExperiment.reachable_card_of_certificates D n (by omega)
    hs hcomplete (ExactPath.IntervalExperiment.KeyTree.check_sound hsort).1
  simpa only [D,KeyTree.public_size] using result

#print axioms reachable_card_of_kernel_checks
end ExactPath.IntervalExperiment.Kernel
