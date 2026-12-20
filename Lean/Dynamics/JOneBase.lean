import Dynamics.JSpecPair
import Dynamics.JRotationTorus
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

def tilted (r : Times ι → ℝ) (i : ι) (θ : ι → Circle) (V : Equiv.Perm X) (g : X → ℂ) (x : X) :=
  ∑' m, (r m : ℂ) * (phase θ m * g ((V ^ m i) x))

end Dynamics.JointRotation
