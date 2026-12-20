import Dynamics.SixthTransportProfiles
/-! # Global and local mixtures on the actual extension -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}

namespace Saturation

theorem disintegrate_below {Ω : Type} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (h : G ≤ H) (hm : H ≤ m) :
    ∀ᵐ w ∂σ, condExpKernel σ G w =
      (condExpKernel σ H).comap id (measurable_id'' hm) ∘ₘ condExpKernel σ G w := by
  let π := (condExpKernel σ H).comap id (measurable_id'' hm)
  have sub := h.trans hm
  have test (s : Set Ω) (hs : MeasurableSet s) :
      ∀ᵐ w ∂σ, condExpKernel σ G w s = (π ∘ₘ condExpKernel σ G w) s := by
    let f := s.indicator (fun _ => (1:ℝ))
    have hf : Integrable f σ := (integrable_const _).indicator hs
    have he := condExp_ae_eq_integral_condExpKernel hm hf
    have h' : ∀ᵐ y ∂condExpKernel σ G ∘ₘ (σ.trim sub),
        (σ[f|H]) y = ∫ z, f z ∂π y := by
      rw [condExpKernel_comp_trim sub]
      exact he
    filter_upwards [condExp_ae_eq_integral_condExpKernel sub hf,
      condExp_condExp_of_le h hm (f := f) (μ := σ),
      condExp_ae_eq_integral_condExpKernel sub (integrable_condExp (μ := σ) (m := H) (f := f)),
      ae_of_ae_trim sub (Measure.ae_ae_of_ae_comp h')] with w hw ht hd he'
    have step : (∫ y, f y ∂condExpKernel σ G w) = ∫ y, f y ∂(π ∘ₘ condExpKernel σ G w) := by
      have hi : Integrable f (π ∘ₘ condExpKernel σ G w) :=
        (integrable_const _).indicator hs
      refine hw.symm.trans (ht.symm.trans (hd.trans ((integral_congr_ae he').trans ?_)))
      rw [Measure.comp_eq_comp_const_apply] at hi ⊢
      exact (Kernel.integral_comp hi).symm
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa only [f,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] using step
  let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : MeasurableSpace.generateFrom C = m :=
    generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet
  have hc : C.Countable := countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  haveI : Countable C := hc.to_subtype
  have measurable (s : C) : MeasurableSet s.val := by
    rw [← gen]
    exact MeasurableSpace.measurableSet_generateFrom s.property
  have piC : IsPiSystem C := fun _ hs _ ht _ => alg.inter_mem hs ht
  filter_upwards [ae_all_iff.mpr (fun s : C => test _ (measurable s))] with z hz
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ)
    gen.symm piC (Set.iUnion_const _) (fun _ => alg.univ_mem) (fun _ => measure_ne_top _ _)
    (fun _ hs => hz ⟨_,hs⟩)

end Saturation

namespace Saturation.Inverse.Ordered.Data
variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} (A : Data μ U ρ code u s)
  (B : Obj A.layout)

theorem joined_mixture :
    ∀ᵐ w ∂(B.val.base.L 1).μ, (A.joined B w).toMeasure = joint B 0 ∘ₘ A.globalLaw B 1 w := by
  filter_upwards [disintegrate_below (B.val.base.L 1).μ (B.property.included 1) (B.val.base.L 1).sub] with w hw
  exact (congrArg (Measure.map (slots B 0)) hw).trans (Measure.map_comp _ _ (slots_meas B 0))

theorem bottom_mixture :
    ∀ᵐ w ∂(B.val.base.L 1).μ, A.bottom B w = (B.val.base.L 0).posterior ∘ₘ A.bottom B w :=
  (B.val.base.preserve (A.layout.last 0 A.ref)).quasiMeasurePreserving.ae
    (disintegrate_below (B.val.base.L 0).μ (B.property.included 0) (B.val.base.L 0).sub)

end Saturation.Inverse.Ordered.Data
end Dynamics.JointRotation.Join
