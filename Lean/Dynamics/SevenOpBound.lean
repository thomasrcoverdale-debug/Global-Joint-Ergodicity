import Dynamics.SevenOpRow
import Dynamics.SevenLiftEdge

/-! # Row bound for the actual matched transition -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.FixedBase
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 2200

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y}
  {ξ : Kernel Q (I → Y)} {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} [IsMarkovKernel ξ]
  [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
  [StandardBorelSpace U] [StandardBorelSpace Q] [Nonempty Q]
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] [IsMarkovKernel π]
  (h : FixedBase ν ρ κ ξ e K π L D W E) (ha : MeasurableSet A)

theorem step_bound {μ : Measure Q} [IsProbabilityMeasure μ] {c : ℝ≥0∞}
    (change : μ ≤ c • ρ) (i j : I) (ne : i ≠ j) :
    ∀ᵐ z ∂Counted.law ν (domains ρ D E A),
      (meanKernel μ (h.step ha i j) z).map Prod.fst ≤ c • ν := by
  have pair := Counted.product_from_pair (h.meas i) (h.meas j)
    (h.mix i) (h.point i) (h.pair i j ne)
  rw [h.glob] at pair
  exact Counted.first_bound (h.meas i) (h.meas j) (h.target_meas ha i j)
    (fun _ _ => rfl) (h.side.mono fun _ hq => hq i) pair change

end Dynamics.JointRotation.Join.Profiles.FixedBase
