import Dynamics.SixthChart
import Dynamics.SixthDescend

/-! # Local representatives from conditional code agreement -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace
noncomputable section
namespace Dynamics.JointRotation.Join.LocalChart
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1800
variable {T Q K I : Type} [MeasurableSpace T] [StandardBorelSpace T]
    [MeasurableSpace Q] [MeasurableSpace K] [Fintype I]
    {ν : Measure T} {π : Measure Q} {k : I → Kernel T Q} [∀ i, IsMarkovKernel (k i)]
    {κ : Kernel T K} [IsMarkovKernel κ] {ξ : Kernel Q (I → K)} [IsMarkovKernel ξ]
    {η : I → Kernel Q K} [∀ i, IsMarkovKernel (η i)] {e : I → Q → T} {u : K → T}

structure DrawSystem (π : Measure Q) (ν : Measure T) (k : I → Kernel T Q)
    (κ : Kernel T K) (ξ : Kernel Q (I → K)) (η : I → Kernel Q K)
    (e : I → Q → T) (u : K → T) : Prop where
  maps : ∀ i, MeasurePreserving (e i) π ν
  lower : Measurable u
  mix : ∀ i, π = k i ∘ₘ ν
  read : ∀ᵐ t ∂ν, ∀ᵐ y ∂κ t, u y = t
  point : ∀ i, ∀ᵐ t ∂ν, ∀ᵐ p ∂k i t, e i p = t
  marg : ∀ i, ∀ᵐ p ∂π, η i p = κ (e i p)
  cross : ∀ i j, ∀ᵐ t ∂ν, ∀ᵐ p ∂k i t, ∀ᵐ q ∂k j t, ∀ f g,
    Appears (ξ p) i (κ t) f → Appears (ξ q) j (κ t) g →
    (∫ x, ⟪f x,g x⟫_ℂ ∂κ t) = 0 ∨ LineEq (κ t) g f

end Dynamics.JointRotation.Join.LocalChart
