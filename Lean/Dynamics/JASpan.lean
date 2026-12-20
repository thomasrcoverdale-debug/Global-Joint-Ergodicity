import Dynamics.JRotationPure
open Filter MeasureTheory Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Dynamics.JointRotation
variable {ι X A : Type} [Fintype ι]

variable {M K : Type} [MeasurableSpace K]
inductive Lin (χ : M → K → Circle) : (K → ℂ) → Prop
  | atom (v : M) (c : ℂ) : Lin χ (fun x => c * (χ v x : ℂ))
  | add {g k} (h : Lin χ g) (h' : Lin χ k) : Lin χ (g+k)

def ApproxLin (χ : M → K → Circle) (μ : Measure K) (f : K → ℂ) : Prop :=
  BM f ∧ ∀ ε : ℝ, 0 < ε → ∃ w, Lin χ w ∧ (∫ x, ‖f x - w x‖ ∂μ) < ε
end Dynamics.JointRotation
