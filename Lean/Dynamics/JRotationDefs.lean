import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter MeasureTheory Topology
open scoped BigOperators
noncomputable section
namespace Dynamics.JointRotation
/-! # Joint averages over countably supported sampling laws
The normalization by the square of the L² norm avoids square roots at the limit.
The frequencies are unit complex numbers, using multiplication as the group law.
-/

variable {ι : Type} [Fintype ι]

/-- Point masses of a probability law on the time lattice. -/
def Law (ρ : (ι → ℤ) → ℝ) : Prop :=
  (∀ m, 0 ≤ ρ m) ∧ HasSum ρ 1

/-- Fourier coefficient at a tuple of unit complex numbers. -/
def fourier (ρ : (ι → ℤ) → ℝ) (θ : ι → Circle) : ℂ :=
  ∑' m : ι → ℤ, (ρ m : ℂ) * ∏ i, (θ i : ℂ) ^ (m i)

/-- Joint average for the given law, maps and observables. -/
def average {X : Type} (ρ : (ι → ℤ) → ℝ) (U : ι → Equiv.Perm X)
    (f : ι → X → ℂ) (x : X) : ℂ :=
  ∑' m : ι → ℤ, (ρ m : ℂ) * ∏ i, f i ((U i ^ (m i)) x)

/-- Global criterion tested on pointwise unit-bounded observables. The maps are
invertible, jointly commuting, individually ergodic and have measurable inverses. -/
def Global (ρ : ℕ → (ι → ℤ) → ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (U : ι → Equiv.Perm X), (∀ i, Ergodic (U i) μ) →
    (∀ i, Measurable ⇑(U i)⁻¹) → (∀ i j, Commute (U i) (U j)) →
    ∀ f : ι → X → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
      Tendsto (fun n => ∫ x, ‖average (ρ n) U f x - ∏ i, ∫ y, f i y ∂μ‖ ^ 2 ∂μ)
        atTop (𝓝 0)

end Dynamics.JointRotation

