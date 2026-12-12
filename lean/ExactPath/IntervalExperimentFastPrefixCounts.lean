import ExactPath.IntervalExperimentFastPrefix

namespace ExactPath.IntervalExperiment.Kernel.Finite
set_option maxHeartbeats 0

/-- Numerical corollaries for every smaller reported order, using the existing
literal prefix certificates rather than another computational trust route. -/
theorem prefix_count {n count lo hi : Nat} (hn : n≤9)
    (hordered : (IntervalExperimentPackedPilot.catalogue n).check lo hi=true)
    (hsize : (IntervalExperimentPackedPilot.catalogue n).size=count) :
    Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable n es}=count := by
  have h := reachable_card_of_kernel_checks IntervalExperimentPackedPilot.catalogue
    IntervalExperimentPackedPilot.families 9 n lo hi (by decide) hn rfl rfl
    (by
      intro j hj hK
      cases j with
      | zero => omega
      | succ j => cases j with | zero => omega | succ j => rfl)
    IntervalExperimentPackedPilot.all_witnesses IntervalExperimentPackedPilot.all_closed hordered
  exact h.trans hsize

theorem exact_orders_1 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 1 es}=1 :=
  prefix_count (lo:=0) (hi:=1) (by decide) (by decide +kernel) rfl

theorem exact_orders_2 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 2 es}=1 :=
  prefix_count (by decide) IntervalExperimentPackedPilot.ordered2 IntervalExperimentPackedPilot.size2

theorem exact_orders_3 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 3 es}=1 :=
  prefix_count (by decide) IntervalExperimentPackedPilot.ordered3 IntervalExperimentPackedPilot.size3

theorem exact_orders_4 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 4 es}=2 :=
  prefix_count (by decide) IntervalExperimentPackedPilot.ordered4 IntervalExperimentPackedPilot.size4

theorem exact_orders_5 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 5 es}=6 :=
  prefix_count (by decide) IntervalExperimentPackedPilot.ordered5 IntervalExperimentPackedPilot.size5

theorem exact_orders_6 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 6 es}=19 :=
  prefix_count (by decide) IntervalExperimentPackedPilot.ordered6 IntervalExperimentPackedPilot.size6

theorem exact_orders_7 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 7 es}=65 :=
  prefix_count (by decide) IntervalExperimentPackedPilot.ordered7 IntervalExperimentPackedPilot.size7

theorem exact_orders_8 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 8 es}=225 :=
  prefix_count (by decide) IntervalExperimentPackedPilot.ordered8 IntervalExperimentPackedPilot.size8

theorem exact_orders_9 : Nat.card {es : ExactPath.IntervalExperiment.Order // ExactPath.IntervalExperiment.Reachable 9 es}=810 :=
  prefix_count (by decide) IntervalExperimentPackedPilot.ordered9 IntervalExperimentPackedPilot.size9

theorem literal_orders_length_1 : (ExactPath.IntervalExperiment.orders 1).length=1 :=
  (ExactPath.IntervalExperiment.reachable_card 1).symm.trans exact_orders_1

theorem literal_orders_length_2 : (ExactPath.IntervalExperiment.orders 2).length=1 :=
  (ExactPath.IntervalExperiment.reachable_card 2).symm.trans exact_orders_2

theorem literal_orders_length_3 : (ExactPath.IntervalExperiment.orders 3).length=1 :=
  (ExactPath.IntervalExperiment.reachable_card 3).symm.trans exact_orders_3

theorem literal_orders_length_4 : (ExactPath.IntervalExperiment.orders 4).length=2 :=
  (ExactPath.IntervalExperiment.reachable_card 4).symm.trans exact_orders_4

theorem literal_orders_length_5 : (ExactPath.IntervalExperiment.orders 5).length=6 :=
  (ExactPath.IntervalExperiment.reachable_card 5).symm.trans exact_orders_5

theorem literal_orders_length_6 : (ExactPath.IntervalExperiment.orders 6).length=19 :=
  (ExactPath.IntervalExperiment.reachable_card 6).symm.trans exact_orders_6

theorem literal_orders_length_7 : (ExactPath.IntervalExperiment.orders 7).length=65 :=
  (ExactPath.IntervalExperiment.reachable_card 7).symm.trans exact_orders_7

theorem literal_orders_length_8 : (ExactPath.IntervalExperiment.orders 8).length=225 :=
  (ExactPath.IntervalExperiment.reachable_card 8).symm.trans exact_orders_8

theorem literal_orders_length_9 : (ExactPath.IntervalExperiment.orders 9).length=810 :=
  (ExactPath.IntervalExperiment.reachable_card 9).symm.trans exact_orders_9

end ExactPath.IntervalExperiment.Kernel.Finite
