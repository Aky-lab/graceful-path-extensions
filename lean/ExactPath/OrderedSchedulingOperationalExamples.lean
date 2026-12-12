import ExactPath.OrderedSchedulingOperationalPacketCorrectness

namespace ExactPath.OrderedPattern.Scheduling.Operational

/-- Kernel reduction of the fully traced evaluator on the empty index type. -/
example : (evaluate (#v[] : BoolMatrix 0) (#v[] : RatMatrix 0) 1).value=false := by decide +kernel

/-- A singleton tree has no edge inequalities. -/
example : (evaluate (#v[#v[false]] : BoolMatrix 1) (#v[#v[0]] : RatMatrix 1) 1).value=true := by
  decide +kernel

example : (packetEvaluate (#v[#v[false]] : BoolMatrix 1) (#v[#v[0]] : RatMatrix 1)).value=true := by
  decide +kernel

end ExactPath.OrderedPattern.Scheduling.Operational
