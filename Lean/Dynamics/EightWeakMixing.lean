import Dynamics.JRotationDefs

/-! ## Scalar tests for weak ergodicity of logarithmic blocks -/
open MeasureTheory Filter Topology
noncomputable section
namespace Dynamics.ThreeDot

variable {X : Type} [MeasurableSpace X]

/-- Ordinary mixing in scalar form. The second test is arbitrary and can
therefore include the conjugation of a complex Hilbert space test. -/
def Mixing (μ : Measure X) (U : Equiv.Perm X) : Prop :=
  ∀ f g : X → ℂ, MemLp f 2 μ → MemLp g 2 μ →
    Tendsto (fun k : ℕ => ∫ x, f ((U^k) x) * g x ∂μ)
      atTop (𝓝 ((∫ x, f x ∂μ) * (∫ x, g x ∂μ)))

/-- Average over the positive integers 1 through N. -/
def logAvg (f : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, f (Nat.log 2 (r+1))

def WeakErgodic (μ : Measure X) (U : Equiv.Perm X) : Prop :=
  ∀ f g : X → ℂ, MemLp f 2 μ → MemLp g 2 μ →
    Tendsto (logAvg fun k => ∫ x, f ((U^k) x) * g x ∂μ)
      atTop (𝓝 ((∫ x, f x ∂μ) * (∫ x, g x ∂μ)))

end Dynamics.ThreeDot
