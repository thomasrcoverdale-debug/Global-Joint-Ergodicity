import Dynamics.EightFamiliesApplications
import Dynamics.EightAEProject

/-! # Simultaneous preservation on conditional laws
For a common field of invariant sets, all generators preserve almost every
conditional law. Only countably many tests are used in the disintegration. -/
open MeasureTheory MeasurableSpace ProbabilityTheory Filter Topology Finset
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Sequences
open Decomposition
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1600
variable {ι X : Type} [Fintype ι] {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Equiv.Perm X} {U : ι → Equiv.Perm X}

private theorem local_one (hm : m ≤ m₀) (sub : m ≤ invariants T) (ht : MeasurePreserving T μ μ) {s : Set X} (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, condExpKernel μ m x (T ⁻¹' s) = condExpKernel μ m x s := by
  let g := s.indicator (fun _ => (1:ℝ))
  have mg : Measurable g := measurable_const.indicator hs
  have hg : Integrable g μ := (integrable_const _).indicator hs
  have hg' : Integrable (g ∘ T) μ := (ht.integrable_comp hg.aestronglyMeasurable).mpr hg
  have e : μ[g|m] =ᵐ[μ] μ[g ∘ T|m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hg'
      (fun _ _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro a ha _
    rw [setIntegral_condExp hm hg ha]
    exact (invariant_integral ht (sub _ ha) mg).symm
  filter_upwards [e,condExp_ae_eq_integral_condExpKernel hm hg,
    condExp_ae_eq_integral_condExpKernel hm hg'] with x ex hx hy
  have h := hy.symm.trans (ex.symm.trans hx)
  change (∫ y, (T ⁻¹' s).indicator (1 : X → ℝ) y ∂condExpKernel μ m x) =
    ∫ y, s.indicator (1 : X → ℝ) y ∂condExpKernel μ m x at h
  rw [integral_indicator_one (ht.measurable hs),integral_indicator_one hs] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

private theorem local_pres (hm : m ≤ m₀) (sub : m ≤ invariants T) (ht : MeasurePreserving T μ μ) :
    ∀ᵐ x ∂μ, MeasurePreserving T (condExpKernel μ m x) (condExpKernel μ m x) := by
  filter_upwards [ae_all_iff.mpr fun t => local_one hm sub ht (cells_measurable t)] with x hx
  refine ⟨ht.measurable,ext_of_generate_finite _ cells_generate cells_inter ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    rw [Measure.map_apply ht.measurable (cells_measurable _),hx]
  rw [Measure.map_apply ht.measurable MeasurableSet.univ,Set.preimage_univ]


theorem law_pres (hu : ∀ i, Pres μ (U i)) (hm : m ≤ m₀) (sub : ∀ i, m ≤ invariants (U i)) :
    ∀ᵐ x ∂μ, ∀ i, Pres (condExpKernel μ m x) (U i) := by
  apply ae_all_iff.mpr
  intro i
  have ht : MeasurePreserving (U i) μ μ := by simpa using hu i 1
  have hi : Measurable ⇑(U i)⁻¹ := by simpa using (hu i (-1)).measurable
  exact (local_pres hm (sub i) ht).mono fun _ h => pres_of_maps h hi

end Dynamics.JointRotation.Sequences
