import Dynamics.SevenOpCounted
import Mathlib.Probability.ConditionalProbability

/-! # Recovering the edge equation on a positive event -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
variable {Q : Type} [MeasurableSpace Q] {ρ : Measure Q} [IsProbabilityMeasure ρ]
    {π : Kernel Q Q} [IsMarkovKernel π] {A : Set Q}

theorem restrict_global (ha : MeasurableSet A) :
    (ρ.restrict A) ⊗ₘ π = (ρ ⊗ₘ π).restrict (Prod.fst ⁻¹' A) := by
  ext s hs
  rw [Measure.restrict_apply hs,Measure.compProd_apply hs,
    Measure.compProd_apply (hs.inter (measurable_fst ha)),← lintegral_indicator ha]
  apply lintegral_congr
  intro b
  by_cases hb : b ∈ A
  · simp [hb,Set.preimage_inter,Set.preimage]
  · simp [hb,Set.preimage_inter,Set.preimage]

theorem on_event (ha : MeasurableSet A) {R : Q × Q → Prop}
    (h : ∀ᵐ z ∂(ProbabilityTheory.cond ρ A) ⊗ₘ π, R z) :
    ∀ᵐ z ∂ρ ⊗ₘ π, z.1 ∈ A → R z := by
  rw [ProbabilityTheory.cond,Measure.compProd_smul_left,
    Measure.ae_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top ρ A)),
    restrict_global ha,ae_restrict_iff' (measurable_fst ha)] at h
  exact h

theorem event_law (ha : MeasurableSet A) {R : Q → Prop}
    (h : ∀ᵐ z ∂ρ, z ∈ A → R z) : ∀ᵐ z ∂ProbabilityTheory.cond ρ A, R z := by
  rw [ProbabilityTheory.cond,Measure.ae_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top ρ A)),
    ae_restrict_iff' ha]
  exact h

end Dynamics.JointRotation.Join.Profiles
