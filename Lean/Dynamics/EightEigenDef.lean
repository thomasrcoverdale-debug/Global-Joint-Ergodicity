import Dynamics.EightFamiliesErgodic
import Dynamics.EightPhases

/-! # Global equidistribution in the eigenfunction formulation
Kuca, Definitions B.1 and 2.3(i). We use L∞ representatives. Neither the
system nor its individual transformations need be ergodic here. -/
open Filter MeasureTheory MeasurableSpace Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Diagonal Convergence
variable {ι X : Type} [Fintype ι] [MeasurableSpace X]

def EigenOn (μ : Measure X) (T : Equiv.Perm X) (f : X → ℂ) : Prop :=
  EssentialTest μ f ∧ ∃ z : X → ℂ, EssentialTest μ z ∧
    ∀ᵐ x ∂μ, z (T x) = z x ∧ f (T x) = z x * f x ∧
      (‖f x‖ = 0 ∨ ‖f x‖ = 1) ∧ (f x = 0 → z x = 0)

def GoodForEquidistribution (a : ι → ℕ → ℤ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (V : ι → Equiv.Perm Y), (∀ i, Pres ν (V i)) →
    (∀ i j, Commute (V i) (V j)) → ∀ F : ι → Y → ℂ,
    (∀ i, EigenOn ν (V i) (F i)) → InvariantLimit a ν V F

end Dynamics.JointRotation.Sequences
