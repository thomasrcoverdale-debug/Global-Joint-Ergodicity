import Dynamics.EightDotAlgExample
import Dynamics.EightWeakResult

/-! # Failure of the all-weak criterion on the three-dot system
See `Counterexample` for the full statement in signed floor times. -/
noncomputable section
namespace Dynamics.ThreeDot
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 2200

theorem dual_standard (R : Type) [AddCommGroup R] [Countable R] :
    StandardBorelSpace (dual R) := by
  letI : MetricSpace (dual R) := TopologicalSpace.metrizableSpaceMetric (dual R)
  infer_instance

theorem counterexample :
    Counterexample (haar K) (pull au) (pull av) (ev (1:K)) := by
  letI := dual_standard K
  exact example_three_dot.counterexample

end Dynamics.ThreeDot
