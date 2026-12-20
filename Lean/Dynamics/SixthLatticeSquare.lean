import Dynamics.SixthTransportLocal
import Dynamics.FifthKernelCode

/-! # Relative square at the chosen global law for every centered test

The test may depend on the chosen global point. Transfer the kernel
identity first and then instantiate the distal theorem on that point's
bottom measure, whose original marginal is the same fixed law. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Plane.Shared Saturation Saturation.Inverse Saturation.Inverse.Ordered Ordered Ordered.Regression
open Saturation.Inverse.Relative
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1536
attribute [local instance high] Ordered.labelMeas Ordered.labelBorel Ordered.labelCompact Ordered.labelMetric

namespace Saturation.Inverse.Ordered.Data
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} (A : Data μ U ρ code u s) (B : Obj A.layout)
  [Nonempty (B.val.base.L 0).X]
  {d : (B.val.base.L 0).X → ℕ → Bool}

theorem bottom_square_all (hd : FactorCode (B.val.base.L 0).μ (B.val.base.L 0).H d) :
    ∀ᵐ w ∂(B.val.base.L 1).μ, ∀ f : K → ℂ, BM f →
      (μ.map code)[f | distalField (μ.map code) A.gen] =ᵐ[μ.map code] 0 →
      ∀ᵐ t ∂(A.bottom B w).map d, let κ := cells (B.val.base.L 0).μ d t
      ∀ᵐ z ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
        (fun n y => f (A.originalZero B (A.timeZero B n y))) N z) atTop (𝓝 0) := by
  letI : MetricSpace K := metrizableSpaceMetric K
  haveI : StandardBorelSpace K := inferInstance
  haveI : IsProbabilityMeasure (μ.map code) := isProbabilityMeasure_map A.hc.aemeasurable
  have ae := ae_inside (B.val.sub 0) (hd.cells_eq.and (A.originalZero_kernel B))
  have mp := (B.val.base.preserve (A.layout.last 0 A.ref)).quasiMeasurePreserving
  filter_upwards [mp.ae ae,mp.ae (A.global_original B),A.bottom_code B hd] with w h read code_ok f hf cf
  obtain ⟨mix,hr,_⟩ := code_ok
  refine distal_marked_extension A.gen_pres hf cf (A.originalZero B) ?_ ?_
    (A.timeZero B) (A.originalZero_time B)
  · rw [← mix]
    exact read
  · have h' : ∀ᵐ y ∂A.bottom B w, MeasurePreserving (A.originalZero B)
        (cells (B.val.base.L 0).μ d (d y))
        (condExpKernel (μ.map code) (distalField (μ.map code) A.gen) (A.originalZero B y)) :=
      h.mono fun _ hy => by rw [hy.1]; exact hy.2
    rw [mix] at h'
    filter_upwards [Measure.ae_ae_of_ae_comp h',hr] with t ht rt
    filter_upwards [ht,rt] with y hy ey
    rwa [ey] at hy

end Saturation.Inverse.Ordered.Data
end Dynamics.JointRotation.Join
