import Dynamics.EightDotAlgEscape
import Dynamics.EightDotAlgPhase
import Dynamics.EightDualEnd

/-! # Three-dot example on the compact dual of the frequency ring -/
noncomputable section
namespace Dynamics.ThreeDot

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 2100

theorem example_three_dot : Example (haar K) (pull au) (pull av) (ev (1:K)) :=
  dual_example (R := K) exists_phase au av commute escapes 1 one_ne_zero char2 triple

end Dynamics.ThreeDot
