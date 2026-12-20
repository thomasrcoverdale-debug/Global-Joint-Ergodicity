import Dynamics.FifthKernelState
import Dynamics.FifthMarked

/-! # Pointwise decay on the enlarged level-zero state
The same centered test that retains the signal on the original joining
has the required almost-everywhere decay on the actual parameter fibres
of every admissible ordered extension. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Dynamics.JointRotation.Join
open Ordered Saturation.Inverse
open Saturation.Inverse.Ordered Saturation.Inverse.Relative
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Saturation.Inverse.Ordered.Data
variable {ι X K : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [MetrizableSpace K] [SecondCountableTopology K] {code : X → K}
  {u : Ultrafilter ℕ} {s : Finset (Slots ι)} (A : Data μ U ρ code u s)
  (B : Obj A.layout)

theorem originalZero_square {f : K → ℂ} (hf : BM f)
    (cf : (μ.map code)[f | distalField (μ.map code) A.gen] =ᵐ[μ.map code] 0) :
    ∀ᵐ y ∂(B.val.base.L 0).μ,
      let κ := condExpKernel (B.val.base.L 0).μ (B.val.base.L 0).H y
      ∀ᵐ z ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
        (fun n w => f (A.originalZero B (A.timeZero B n w))) N z) atTop (𝓝 0) := by
  letI : MetricSpace K := metrizableSpaceMetric K
  haveI : StandardBorelSpace K := inferInstance
  haveI : IsProbabilityMeasure (μ.map code) := isProbabilityMeasure_map A.hc.aemeasurable
  have h := (A.originalZero_pres B).quasiMeasurePreserving.ae (distal_marked A.gen_pres hf cf)
  filter_upwards [A.originalZero_kernel B,h] with y hp hy
  have good := (hp.prod hp).quasiMeasurePreserving.ae hy
  simpa only [Dynamics.Joint.Strip.square,Dynamics.Joint.Strip.cross,Prod.map_apply,
    A.originalZero_time B] using good

end Saturation.Inverse.Ordered.Data

namespace Obstruction
variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {U : ι → Equiv.Perm X} {ρ : ℕ → Times ι → ℝ}
  {o : Obstruction μ U ρ} [CompactSpace (Metric.closedBall (0:ℂ) o.R)]
  {f : Slots ι → Model U o.R → ℂ}
  (A : Data μ U ρ (encode U o.hb) o.u o.s) (B : Obj A.layout)

theorem Marked.extension_square (h : o.Marked o.index f)
    (gen : A.gen = modelTime U o.R o.index) :
    ∀ᵐ y ∂(B.val.base.L 0).μ,
      let κ := condExpKernel (B.val.base.L 0).μ (B.val.base.L 0).H y
      ∀ᵐ z ∂κ.prod κ, Tendsto (fun N : ℕ => Dynamics.Joint.Strip.square
        (fun n w => f o.i (A.originalZero B (A.timeZero B n w))) N z) atTop (𝓝 0) := by
  apply A.originalZero_square B ⟨h.measurable _,1,zero_le_one,h.bounded _⟩
  rw [gen]
  exact h.centered

end Obstruction
end Dynamics.JointRotation.Join
