import Dynamics.SevenOpSquare

/-! # A kernel family and its actual average
The globals are averaged before evaluating the density names. The
counted pair law of this average is the mixture of the pair laws. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Classical InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Dynamics.Joint.Support
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1600
variable {Z B : Type} [MeasurableSpace Z] [MeasurableSpace B] {ξ : Measure Z} [SigmaFinite ξ]
  {μ : Measure B} [IsProbabilityMeasure μ] {T : Kernel (B × Z) Z} [IsMarkovKernel T]

def atGlobal (T : Kernel (B × Z) Z) (b : B) : Kernel Z Z :=
  T.comap (Prod.mk b) measurable_prodMk_left

instance (b : B) : IsMarkovKernel (atGlobal T b) := by unfold atGlobal; infer_instance

def meanKernel (μ : Measure B) (T : Kernel (B × Z) Z) : Kernel Z Z :=
  T ∘ₖ (Kernel.const Z μ ×ₖ Kernel.id)

instance : IsMarkovKernel (meanKernel μ T) := by unfold meanKernel; infer_instance

theorem meanKernel_apply (μ : Measure B) [IsProbabilityMeasure μ]
    (T : Kernel (B × Z) Z) (z : Z) {s} (hs : MeasurableSet s) :
    meanKernel μ T z s = ∫⁻ b, T (b,z) s ∂μ := by
  rw [meanKernel,Kernel.comp_apply' _ _ _ hs,
    Kernel.lintegral_prod_id (T.measurable_coe hs),Kernel.const_apply]

theorem counted_rows (ξ : Measure Z) [SigmaFinite ξ]
    (T : Kernel (B × Z) Z) [IsMarkovKernel T] (b : B) :
    (Kernel.const B ξ ⊗ₖ T) b = ξ ⊗ₘ atGlobal T b := by
  ext s hs
  rw [Kernel.compProd_apply hs,Measure.compProd_apply hs,Kernel.const_apply]
  simp only [atGlobal,Kernel.comap_apply]

theorem counted_mixture (ξ : Measure Z) [SigmaFinite ξ]
    (μ : Measure B) [IsProbabilityMeasure μ] (T : Kernel (B × Z) Z) [IsMarkovKernel T] :
    (Kernel.const B ξ ⊗ₖ T) ∘ₘ μ = ξ ⊗ₘ meanKernel μ T := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),Measure.compProd_apply hs]
  simp_rw [Kernel.compProd_apply hs,Kernel.const_apply,meanKernel_apply μ T _ (measurable_prodMk_left hs)]
  have m : Measurable (fun p : B × Z => T p (Prod.mk p.2 ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left (κ := T) ((measurable_fst.snd.prodMk measurable_snd) hs)
  exact lintegral_lintegral_swap m.aemeasurable

theorem mean_stat (stat : ∀ᵐ b ∂μ, atGlobal T b ∘ₘ ξ = ξ) :
    meanKernel μ T ∘ₘ ξ = ξ := by
  rw [← Measure.snd_compProd,← counted_mixture]
  ext s hs
  rw [Measure.snd,Measure.map_apply measurable_snd hs,Measure.bind_apply (measurable_snd hs)
    (Kernel.aemeasurable _)]
  trans ∫⁻ _b, ξ s ∂μ
  · apply lintegral_congr_ae
    filter_upwards [stat] with b hb
    rw [counted_rows,← Measure.map_apply measurable_snd hs,← Measure.snd,Measure.snd_compProd,hb]
  · simp

theorem operator_mean (stat : ∀ᵐ b ∂μ, atGlobal T b ∘ₘ ξ = ξ) :
    Mean μ (fun b => transition ξ (atGlobal T b)) (transition ξ (meanKernel μ T)) := by
  intro v w
  have hi := edge_integrable (mean_stat stat) v w
  rw [← counted_mixture,Measure.comp_eq_comp_const_apply] at hi
  rw [edge_inner (mean_stat stat),← counted_mixture,Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp hi]
  apply integral_congr_ae
  filter_upwards [stat] with b hb
  rw [counted_rows,edge_inner hb]

end Dynamics.Joint.Support
