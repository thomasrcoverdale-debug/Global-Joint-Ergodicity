import Dynamics.SevenLiftTriple

/-! # Joint law from a conditional projection
A preserving kernel that retains the first coordinate and gives the
specified conditional law of the second supplies the joint law. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
noncomputable section
namespace Dynamics.JointRotation.Join.Profiles
set_option maxHeartbeats 1500000

theorem map_triple_mp {Ω Q Z : Type} [MeasurableSpace Ω] [MeasurableSpace Q]
    [MeasurableSpace Z] {σ : Measure Ω} {π : Measure Q} [IsProbabilityMeasure π]
    {ξ : Kernel Ω Ω} [IsMarkovKernel ξ] (mix : σ = ξ ∘ₘ σ)
    (p : Ω → Q) (mp : MeasurePreserving p σ π) (q : Ω → Z) (mq : Measurable q)
    (P : Kernel Q Z) [IsMarkovKernel P] (post : ∀ᵐ w ∂σ, (ξ w).map q = P (p w))
    (read : ∀ᵐ w ∂σ, ∀ᵐ x ∂ξ w, p x = p w) :
    σ.map (fun w => (p w,q w)) = π ⊗ₘ P := by
  ext s hs
  rw [Measure.map_apply (mp.measurable.prodMk mq) hs,Measure.compProd_apply hs,
    ← mp.map_eq,lintegral_map (Kernel.measurable_kernel_prodMk_left hs) mp.measurable]
  conv_lhs => rw [mix,Measure.bind_apply ((mp.measurable.prodMk mq) hs) ξ.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [post,read] with w hw hr
  rw [← hw,Measure.map_apply mq (measurable_prodMk_left hs)]
  apply measure_congr
  filter_upwards [hr] with x hx
  change ((p x,q x) ∈ s) = ((p w,q x) ∈ s)
  rw [hx]

end Dynamics.JointRotation.Join.Profiles
