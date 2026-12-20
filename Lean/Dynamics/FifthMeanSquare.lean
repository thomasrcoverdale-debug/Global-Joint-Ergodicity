import Dynamics.FifthMean
import Dynamics.FifthKernel

/-! # The invariant kernel criterion on the actual relatively independent square -/
open MeasureTheory Filter
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

variable {Ω : Type} {Q : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem WeakOver.of_square (hQ : Q ≤ m) (T : Ω ≃ᵐ Ω) (ht : MeasurePreserving T μ μ)
    (hm : Measurable[Q,Q] T) (hm' : Measurable[Q,Q] T.symm)
    (ortho : ∀ f : Ω → ℝ, StronglyMeasurable f → (∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) →
      μ[f|Q] =ᵐ[μ] 0 → ∀ h : Lp ℝ 2 (square μ Q),
      (∀ᵐ p ∂square μ Q, h (T p.1, T p.2) = h p) →
      (∫ p, h p * (f p.1 * f p.2) ∂square μ Q) = 0) :
    WeakOver μ (fun n => T^[n]) m Q :=
  WeakOver.of_invariant_kernels hQ ht (square_fst hQ) (square_snd hQ)
    (square_pres hQ T ht hm hm') (fun {_} => square_integral hQ) ortho

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
