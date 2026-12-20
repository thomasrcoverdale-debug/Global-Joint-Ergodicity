import Dynamics.AdvanceProjection
import Dynamics.FifthMaximalDisjoint

/-! # The real part of the Kronecker projection of an event -/
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative
open Diagonal
variable {X : Type} [MeasurableSpace X]

def pureReal (μ : Measure X) (T : Equiv.Perm X) (A : Set X) (x : X) : ℝ :=
  (Diagonal.project μ (fun _ : Unit => T) (A.indicator (fun _ => (1:ℂ))) x).re

theorem pureReal_meas (μ : Measure X) (T : Equiv.Perm X) (A : Set X) :
    Measurable (pureReal μ T A) :=
  Complex.measurable_re.comp (project_meas μ _ _)

theorem pureReal_bound (μ : Measure X) (T : Equiv.Perm X) (A : Set X) (x : X) :
    ‖pureReal μ T A x‖ ≤ 1 := by
  rw [pureReal,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (project_bound _ _ _ _)

theorem project_indicator_real (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Equiv.Perm X) {A : Set X} (ha : MeasurableSet A) :
    Diagonal.project μ (fun _ : Unit => T) (A.indicator (fun _ => (1:ℂ))) =ᵐ[μ]
      fun x => (↑(μ[A.indicator (fun _ => (1:ℝ))|eigenField μ (fun _ : Unit => T)] x) : ℂ) := by
  let U := fun _ : Unit => T

  have hk := eigenField_le μ U
  let a := A.indicator (fun _ => (1:ℝ))
  let b := A.indicator (fun _ => (1:ℂ))
  have ia : Integrable a μ := (integrable_const _).indicator ha
  have ib : Integrable b μ := (integrable_const _).indicator ha
  have bd (x) : ‖b x‖ ≤ 1 := by by_cases h : x ∈ A <;> simp [b,h]
  have ic : Integrable (fun x => (↑(μ[a|eigenField μ U] x):ℂ)) μ :=
    integrable_condExp.ofReal
  refine (project_ae U (measurable_const.indicator ha) bd).trans ?_
  refine (ae_eq_condExp_of_forall_setIntegral_eq hk ib (fun _ _ _ => ic.integrableOn)
    ?_ (Complex.continuous_ofReal.comp_stronglyMeasurable
      stronglyMeasurable_condExp).aestronglyMeasurable).symm
  intro s hs _
  rw [integral_complex_ofReal,setIntegral_condExp hk ia hs,← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun x => by by_cases h : x ∈ A <;> simp [a,b,h])

theorem pureReal_ae (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Equiv.Perm X) {A : Set X} (ha : MeasurableSet A) :
    pureReal μ T A =ᵐ[μ] μ[A.indicator (fun _ => (1:ℝ))|eigenField μ (fun _ : Unit => T)] := by
  filter_upwards [project_indicator_real μ T ha] with x hx
  exact congrArg Complex.re hx

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
