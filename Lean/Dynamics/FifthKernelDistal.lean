import Dynamics.FifthKernelProducts
import Dynamics.FifthDistal

/-! # The marked relative square over the actual maximal distal field

The result about the original fibres has no ergodic or mixing hypothesis.
Its transfer to a state extension uses the original conditional marginal
at each typical parameter and the equivariance of the original coordinate.
-/
open MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join.Saturation.Inverse.Relative

variable {Ω : Type} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Equiv.Perm Ω} {f : Ω → ℂ}

/-- Pointwise square convergence under the original conditional products. -/
theorem distal_marked (ht : Pres μ T) (hf : BM f)
    (cf : μ[f|distalField μ T] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂(condExpKernel μ (distalField μ T) x).prod
      (condExpKernel μ (distalField μ T) x), Tendsto (fun N : ℕ =>
      Dynamics.Joint.Strip.square (fun n y => f (T^[n] y)) N z) atTop (𝓝 0) := by
  have hQ := distalField_le μ T
  have hp : MeasurePreserving T μ μ := by simpa using ht 1
  have hs : MeasurePreserving (Prod.map T T) (square μ (distalField μ T))
      (square μ (distalField μ T)) := by
    simpa [signedTime] using square_time hQ ht (invariant_distalField μ T) 1
  obtain ⟨hm,C,_,hc⟩ := hf
  exact square_fibres hQ ((weak_distalField ht).square_marked hQ le_rfl hp hs hm
    ⟨C,ae_of_all _ hc⟩ cf)

/-- Simultaneous decay of all scalar coefficients on a typical fibre. -/
theorem distal_coefficients (ht : Pres μ T) (hf : BM f)
    (cf : μ[f|distalField μ T] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, ∀ a : Ω → ℂ, Measurable a → (∀ y, ‖a y‖ ≤ 1) →
      Tendsto (Dynamics.Joint.Strip.Cesaro (fun n => ‖∫ y, f (T^[n] y) * a y
        ∂condExpKernel μ (distalField μ T) x‖)) atTop (𝓝 0) := by
  filter_upwards [distal_marked ht hf cf] with x hx a ma ba
  obtain ⟨hm,C,hC,hc⟩ := hf
  have hp : MeasurePreserving T μ μ := by simpa using ht 1
  exact Dynamics.Joint.Strip.coefficient_decay hC
    (fun n => hm.comp (hp.iterate n).measurable) (fun _ _ => hc _) hx a ma ba

variable {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U] {ν : Measure U}
    {κ : Kernel U Y} [IsMarkovKernel κ]

/-- Transfer to the state kernel appearing in the marked input. The
source of the base point may be sampled from the fibre. No measurable
choice of a representative of the distal factor is required. -/
theorem distal_marked_extension (ht : Pres μ T) (hf : BM f)
    (cf : μ[f|distalField μ T] =ᵐ[μ] 0)
    (x : Y → Ω) (orig : MeasurePreserving x (κ ∘ₘ ν) μ)
    (marg : ∀ᵐ u ∂ν, ∀ᵐ y ∂κ u,
      MeasurePreserving x (κ u) (condExpKernel μ (distalField μ T) (x y)))
    (S : ℕ → Y → Y) (comm : ∀ n y, x (S n y) = T^[n] (x y)) :
    ∀ᵐ u ∂ν, ∀ᵐ z ∂(κ u).prod (κ u), Tendsto (fun N : ℕ =>
      Dynamics.Joint.Strip.square (fun n y => f (x (S n y))) N z) atTop (𝓝 0) := by
  have base := Measure.ae_ae_of_ae_comp
    (orig.quasiMeasurePreserving.ae (distal_marked ht hf cf))
  filter_upwards [base,marg] with u hu hm
  obtain ⟨y,hy,hp⟩ := (hu.and hm).exists
  have good := (hp.prod hp).quasiMeasurePreserving.ae hy
  simpa only [Dynamics.Joint.Strip.square,Dynamics.Joint.Strip.cross,Prod.map_apply,comm]
    using good

end Dynamics.JointRotation.Join.Saturation.Inverse.Relative
