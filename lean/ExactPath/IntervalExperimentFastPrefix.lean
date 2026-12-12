import ExactPath.IntervalExperimentPackedPilotEndpoint

namespace ExactPath.IntervalExperiment.Kernel
set_option maxHeartbeats 0

/-- Reuse the already kernel-checked literal stages through nine unchanged. -/
theorem fast_prefix_sound {C : Nat → KeyTree}
    (hprefix : ∀ n,n≤9 → C n=IntervalExperimentPackedPilot.catalogue n)
    {n : Nat} (hn : n≤9) :
    ExactPath.IntervalExperiment.KeysSound (fun j=>(C j).toPublic) n := by
  have hs := keysSound_of_checks IntervalExperimentPackedPilot.catalogue
    IntervalExperimentPackedPilot.families 9 (by decide) rfl rfl
    (by
      intro j hj hK
      cases j with
      | zero => omega
      | succ j => cases j with | zero => omega | succ j => rfl)
    IntervalExperimentPackedPilot.all_witnesses n hn
  intro code hc
  apply hs code
  simpa only [←hprefix n hn] using hc

theorem fast_prefix_complete {C : Nat → KeyTree}
    (hprefix : ∀ n,n≤9 → C n=IntervalExperimentPackedPilot.catalogue n)
    {n : Nat} (hn : n≤9) {es : ExactPath.IntervalExperiment.Order}
    (he : ExactPath.IntervalExperiment.Reachable n es) :
    ExactPath.IntervalExperiment.orderCode es∈(C n).toPublic.keys := by
  have hb : 0∈(IntervalExperimentPackedPilot.catalogue 1).toPublic.keys := by decide
  have hclosed : ∀ j,2≤j → j≤9 → ExactPath.IntervalExperiment.closureCheck
      (fun k=>(IntervalExperimentPackedPilot.catalogue k).toPublic) j=true := by
    intro j hj hK
    rw [←closureCheck_eq]
    exact IntervalExperimentPackedPilot.all_closed j hj hK
  have hs := ExactPath.IntervalExperiment.complete_from_closure
    (fun k=>(IntervalExperimentPackedPilot.catalogue k).toPublic) 9 (by decide) hb hclosed n hn es he
  simpa only [←hprefix n hn] using hs

end ExactPath.IntervalExperiment.Kernel
