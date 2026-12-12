import ExactPath.IntervalExperimentStage10WitnessAssembly10
import ExactPath.IntervalExperimentStage10IndexAssembly10
import ExactPath.IntervalExperimentStage10ClosureAssembly10
import ExactPath.IntervalExperimentFastCardinality
import ExactPath.IntervalExperimentFastPrefixCounts

namespace ExactPath.IntervalExperiment.Kernel.Stage10
open Finite
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem fastPrefixAt10 (n : Nat) (hn : n≤9) : catalogue n=IntervalExperimentPackedPilot.catalogue n := by
  simp only [catalogue,hn,if_true]

theorem fast_all_witnesses_up_to10 (j : Nat) (hj : 9<j) (hK : j≤10) : (families j).checkAll catalogue j=true := by
  have h : j=10 := by omega
  rcases h with rfl
  · exact fastWitnesses10
theorem fast_all_indices_up_to10 (j : Nat) (hj : 9<j) (hK : j≤10) : (indices j).checkAll catalogue j=true := by
  have h : j=10 := by omega
  rcases h with rfl
  · exact fastIndex10
theorem fast_all_closed_up_to10 (j : Nat) (hj : 9<j) (hK : j≤10) : shiftClosureCheck catalogue masks j=true := by
  have h : j=10 := by omega
  rcases h with rfl
  · exact fastClosed10
theorem exact_orders_10 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 10 es}=2911 := by
  have h := reachable_card_of_fast_extension catalogue families indices 9 10 10 0 2329675494393550981378
    (by decide) (by decide) (by decide)
    (fun j hj=>fast_prefix_sound fastPrefixAt10 hj)
    (fun j hj es he=>fast_prefix_complete fastPrefixAt10 hj he)
    (by intro j hj hK; simp only [catalogue,show ¬j≤9 by omega,if_false])
    fast_all_witnesses_up_to10 fast_all_indices_up_to10 fast_all_closed_up_to10 fastOrdered10
  exact h.trans fastSize10
theorem literal_orders_length_10 : (ExactPath.IntervalExperiment.orders 10).length=2911 :=
  (ExactPath.IntervalExperiment.reachable_card 10).symm.trans exact_orders_10
#print axioms exact_orders_10

/-- This checked prefix can be reused by a later provider without importing
future candidate data into the present checkpoint. -/
theorem soundThrough10 (n : Nat) (hn : n≤10) :
    ExactPath.IntervalExperiment.KeysSound (fun j=>(catalogue j).toPublic) n :=
  keysSound_fast_extension catalogue families 9 10 (by decide)
    (fun j hj=>fast_prefix_sound fastPrefixAt10 hj)
    (by intro j hj hK; simp only [catalogue,show ¬j≤9 by omega,if_false])
    fast_all_witnesses_up_to10 n hn

theorem completeThrough10 (n : Nat) (hn : n≤10)
    (es : ExactPath.IntervalExperiment.Order)
    (he : ExactPath.IntervalExperiment.Reachable n es) :
    ExactPath.IntervalExperiment.orderCode es∈(catalogue n).toPublic.keys :=
  complete_fast_extension catalogue indices 9 10 (by decide) (by decide)
    (fun j hj es he=>fast_prefix_complete fastPrefixAt10 hj he)
    soundThrough10 fast_all_indices_up_to10 fast_all_closed_up_to10 n hn es he

end
end ExactPath.IntervalExperiment.Kernel.Stage10
