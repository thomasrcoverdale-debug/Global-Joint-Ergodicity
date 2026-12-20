import Dynamics.EightCartesianLimits
import Dynamics.EightCartesianDense

/-! # Product averages on all of L²

The bounded simple tensor tests include the indicators of all measurable
rectangles. Their linear span is dense, and the subspace of vectors for
which the product averages converge to their mean is closed. -/

open MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Cartesian
open Convergence
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1800

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

theorem strong_of_tensors (hl : ∀ n, Law (ρ n)) (hu : ∀ i, Pres μ (U i))
    (h : ∀ f : ι → X → ℂ, (∀ i, Measurable (f i)) → (∀ i x, ‖f i x‖ ≤ 1) →
      Tendsto (fun n => ∫ x, ‖expect (ρ n) (fun t => ∏ i, f i ((U i ^ t i) (x i))) -
        (∏ i, ∫ y, f i y ∂μ)‖^2 ∂spaceLaw ι μ) atTop (𝓝 0)) : Strong μ U ρ := by
  let P := limitSubspace (r := ρ) hl (move_pres hu)
  have top : P = ⊤ := rect_dense P (limitSubspace_closed (r := ρ) hl (move_pres hu))
    (fun f hf hb => tensor_mem hl hu f hf hb (h f hf hb))
  intro v
  have hv : v ∈ P := by rw [top]; trivial
  change Tendsto (fun n => op μ U (ρ n) v) atTop (𝓝 (projectOp _ v)) at hv
  rw [projectOp_apply] at hv
  exact hv

end Dynamics.JointRotation.Cartesian
