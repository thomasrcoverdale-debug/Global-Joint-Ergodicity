import Dynamics.SevenSyncTime
import Dynamics.SevenLiftEquiv
import Dynamics.SevenOrbitLabels

/-! # Invariance of each counted edge law under a time translation -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles.FixedBase
open Dynamics.Joint.Strip.Labels Dynamics.Joint.Support
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2100

variable {U Q Y I N : Type} [MeasurableSpace U] [MeasurableSpace Q]
  [MeasurableSpace Y] [Fintype I]
  {ν : Measure U} {ρ : Measure Q} {κ : Kernel U Y} [IsMarkovKernel κ]
  {ξ : Kernel Q (I → Y)} [IsMarkovKernel ξ] {e : I → Q → U} {K : I → Kernel U Q}
  {π : Kernel Q Q} {L : N → Y → ℂ} {D : N → Set U}
  {W : I → N → Set Q} {E : N → I → U → Set Q}
  {A : Set Q} {P : U → U} {T : Y ≃ᵐ Y} {R : Q → Q}
  [Countable N] [MeasurableSpace (Option N)] [MeasurableSingletonClass (Option N)]
  [StandardBorelSpace U] [StandardBorelSpace Q] [Nonempty Q]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsMarkovKernel π]
  {S : Set (Set (N × U))} [Countable S] {B : S → Set Q}

theorem time_step (h : FixedBase ν ρ κ ξ e K π L D W E)
    (part : ProfilePartition ν ρ D E S B) (ha : MeasurableSet A) (pos : 0 < ρ A)
    (mp : Measurable P) (motion : ∀ᵐ t ∂ν, Motion ρ κ L D E t (P t) T)
    (keep : ∀ᵐ b ∂ρ, MeasurePreserving R (π b) (π b))
    (timed : ∀ᵐ q ∂ρ, (∀ i, e i (R q) = P (e i q)) ∧
      MeasurePreserving (fun y i => T (y i)) (ξ q) (ξ (R q))) :
    let σ := timeLabel ρ κ L D E A P T
    ∀ᵐ b ∂ρ, b ∈ A → ∀ i j,
      (Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) b).map (Prod.map σ σ) =
        Counted.law ν (domains ρ D E A) ⊗ₘ atGlobal (h.step ha i j) b := by
  dsimp only
  filter_upwards [h.side,keep,h.time_matching part pos motion keep timed] with b side hb hq ab i j
  exact h.step_equiv ha side side hb (h.timeLabel_meas ha mp T) (hq ab) i j

end Dynamics.JointRotation.Join.Profiles.FixedBase
