import Dynamics.SixthTransportMixture
/-! # A common lower code and its actual local cell measures -/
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

theorem ae_inside {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ] (hm : G ≤ m)
    {P : Ω → Prop} (hP : ∀ᵐ v ∂σ, P v) :
    ∀ᵐ w ∂σ, ∀ᵐ v ∂condExpKernel σ G w, P v := by
  have h : ∀ᵐ v ∂condExpKernel σ G ∘ₘ σ.trim hm, P v := by
    rw [condExpKernel_comp_trim hm]
    exact hP
  exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp h)

theorem mixture_code {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {κ : Kernel Z Y} {d : Y → Z} (hd : Measurable d) {η : Measure Y}
    {π : Kernel Y Y} (h : η = π ∘ₘ η) (he : ∀ᵐ y ∂η, κ (d y) = π y) :
    η = κ ∘ₘ η.map d := by
  refine h.trans ?_
  ext E hE
  rw [Measure.bind_apply hE π.aemeasurable,Measure.bind_apply hE κ.aemeasurable,
    lintegral_map (κ.measurable_coe hE) hd]
  exact lintegral_congr_ae (he.mono fun y hy => congrArg (fun ν : Measure Y => ν E) hy.symm)

namespace Saturation.Inverse.Ordered.Data
variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} (A : Data μ U ρ code u s)
  (B : Obj A.layout)
variable [Nonempty (B.val.base.L 0).X]
  {d : (B.val.base.L 0).X → ℕ → Bool}

theorem bottom_code (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d) :
    ∀ᵐ w ∂(B.val.base.L 1).μ,
      (A.bottom B w = cells (B.val.base.L 0).μ d ∘ₘ (A.bottom B w).map d) ∧
      (∀ᵐ t ∂(A.bottom B w).map d, ∀ᵐ y ∂cells (B.val.base.L 0).μ d t, d y = t) ∧
      (∀ i : s, MeasurePreserving (d ∘ (fun z => slots B 0 z i))
        (A.globalLaw B 1 w) ((A.bottom B w).map d)) := by
  have hm : Measurable d := hd.measurable.mono hd.le le_rfl
  have hr := ae_of_ae_map hm.aemeasurable (cells.read (η := (B.val.base.L 0).μ) hm)
  have hc := ae_inside (B.val.sub 0) (hd.cells_eq.and hr)
  have hp := (B.val.base.preserve (A.layout.last 0 A.ref)).quasiMeasurePreserving.ae hc
  filter_upwards [A.bottom_mixture B,hp,A.global_sides B] with w hw he hs
  refine ⟨mixture_code hm hw (he.mono fun y hy => hy.1),
    lift_ae_on_code hm (he.mono fun y hy => hy.2),?_⟩
  intro i
  have hslot : MeasurePreserving (fun z => slots B 0 z i) (A.globalLaw B 1 w) (A.bottom B w) := by
    let j : A.layout.support := ⟨i.val,i.property⟩
    refine ⟨(measurable_pi_apply j).comp (slots_meas B 0),?_⟩
    exact (Measure.map_map (measurable_pi_apply j) (slots_meas B 0)).symm.trans (hs i)
  exact (show MeasurePreserving d (A.bottom B w) ((A.bottom B w).map d) from ⟨hm,rfl⟩).comp hslot

end Saturation.Inverse.Ordered.Data
end Dynamics.JointRotation.Join
